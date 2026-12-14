import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
One scalar observed along every pair of coordinate axes, with certified first and
mixed derivatives at the common empty input. The axis amplitudes are real.
-/
noncomputable section
namespace MultiTarget
open Finset
variable {A B D J : Type}

structure Probe (A B : Type) where
  run : A → B → ℝ → ℝ → ℝ
  tx : A → B → ℝ → ℝ
  v : ℝ
  x : A → ℝ
  y : B → ℝ
  xy : A → B → ℝ
  at_zero : ∀ a b, run a b 0 0 = v
  tx_zero : ∀ a b, tx a b 0 = x a
  along_x : ∀ a b u, HasDerivAt (fun t => run a b t u) (tx a b u) 0
  along_y : ∀ a b, HasDerivAt (run a b 0) (y b) 0
  mixed : ∀ a b, HasDerivAt (tx a b) (xy a b) 0

namespace Probe
def total [Fintype J] (p : J → Probe A B) : Probe A B where
  run a b t u := ∑ i, (p i).run a b t u
  tx a b u := ∑ i, (p i).tx a b u
  v := ∑ i, (p i).v
  x a := ∑ i, (p i).x a
  y b := ∑ i, (p i).y b
  xy a b := ∑ i, (p i).xy a b
  at_zero a b := by simp only [at_zero]
  tx_zero a b := by simp only [tx_zero]
  along_x a b u := HasDerivAt.fun_sum (fun i _ => (p i).along_x a b u)
  along_y a b := HasDerivAt.fun_sum (fun i _ => (p i).along_y a b)
  mixed a b := HasDerivAt.fun_sum (fun i _ => (p i).mixed a b)

def constant (A B : Type) (c : ℝ) : Probe A B where
  run _ _ _ _ := c
  tx _ _ _ := 0
  v := c
  x _ := 0
  y _ := 0
  xy _ _ := 0
  at_zero _ _ := rfl
  tx_zero _ _ := rfl
  along_x _ _ _ := hasDerivAt_const _ _
  along_y _ _ := hasDerivAt_const _ _
  mixed _ _ := hasDerivAt_const _ _

def left (B : Type) (f : A → ℝ) : Probe A B where
  run a _ t _ := f a * t
  tx a _ _ := f a
  v := 0
  x := f
  y _ := 0
  xy _ _ := 0
  at_zero _ _ := mul_zero _
  tx_zero _ _ := rfl
  along_x a b u := by simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul (f a)
  along_y _ _ := hasDerivAt_const _ _
  mixed _ _ := hasDerivAt_const _ _

def right (A : Type) (f : B → ℝ) : Probe A B where
  run _ b _ u := f b * u
  tx _ _ _ := 0
  v := 0
  x _ := 0
  y := f
  xy _ _ := 0
  at_zero _ _ := mul_zero _
  tx_zero _ _ := rfl
  along_x _ _ _ := hasDerivAt_const _ _
  along_y a b := by simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul (f b)
  mixed _ _ := hasDerivAt_const _ _

theorem calibrated (p : Probe A B) (a : A) (b : B) (c : ℝ)
    (h : ∀ t u, p.run a b t u = c*t*u) : p.xy a b = c := by
  have k : p.tx a b = fun u => c*u := by
    funext u
    have h₁ := p.along_x a b u
    simp_rw [h] at h₁
    have h₂ := ((hasDerivAt_id' (0:ℝ)).const_mul c).mul_const u
    exact h₁.unique (by simpa only [mul_one] using h₂)
  have h₁ := p.mixed a b
  rw [k] at h₁
  exact h₁.unique (by simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul c)

end Probe
end MultiTarget
