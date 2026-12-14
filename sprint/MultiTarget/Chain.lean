import Probe
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.NormNum

/-!
Chain rule for a scalar gate on a finite set of inputs. Only values actually
visited along the probes must be differentiable. In particular division can
be used on its natural open domain.
-/
noncomputable section
namespace MultiTarget
open Finset
open scoped Classical
variable {A B D : Type} [Fintype D]

def axis (i : D) : D → ℝ := fun j => if i = j then 1 else 0
def grad (f : (D → ℝ) → ℝ) (w : D → ℝ) (i : D) :=
  fderiv ℝ f w (axis i)
def hess (f : (D → ℝ) → ℝ) (w : D → ℝ) (i j : D) :=
  grad (fun s => grad f s i) w j

lemma row_expansion (T : (D → ℝ) →L[ℝ] ℝ) (v : D → ℝ) :
    T v = ∑ i, T (axis i) * v i := by
  have he : (∑ i, v i • axis i) = v := by
    funext k
    simp [Finset.sum_apply,axis,Pi.smul_apply,smul_eq_mul,mul_ite]
  calc
    _ = T (∑ i, v i • axis i) := congrArg T he.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

lemma chain {f : (D → ℝ) → ℝ} {g : ℝ → D → ℝ} {dg v : D → ℝ}
    (hf : DifferentiableAt ℝ f v) (hg : HasDerivAt g dg 0) (eq : v = g 0) :
    HasDerivAt (fun t => f (g t)) (∑ i, grad f v i * dg i) 0 := by
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg eq
  rw [row_expansion] at h
  exact h

def center (p : D → Probe A B) := fun i => (p i).v
def along (p : D → Probe A B) (a : A) (b : B) (t u : ℝ) := fun i => (p i).run a b t u

omit [Fintype D] in
theorem along_zero (p : D → Probe A B) (a : A) (b : B) :
    along p a b 0 0 = center p := by funext i; exact (p i).at_zero a b

structure Regular (p : D → Probe A B) (f : (D → ℝ) → ℝ) : Prop where
  start : ContDiffAt ℝ 2 f (center p)
  path : ∀ a b u, DifferentiableAt ℝ f (along p a b 0 u)

theorem regular_of_smooth (p : D → Probe A B) {f : (D → ℝ) → ℝ} (h : ContDiff ℝ 2 f) :
    Regular p f :=
  ⟨h.contDiffAt,fun _ _ _ => h.differentiable (by norm_num) _⟩

lemma regular_grad {p : D → Probe A B} {f : (D → ℝ) → ℝ}
    (h : Regular p f) (i : D) :
    DifferentiableAt ℝ (fun v => grad f v i) (center p) := by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ f) (center p) :=
    h.start.fderiv_right (by norm_num)
  exact (h₁.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

def mixedGate (p : D → Probe A B) (f : (D → ℝ) → ℝ) (a : A) (b : B) :=
    (∑ i, grad f (center p) i * (p i).xy a b) +
    ∑ i, ∑ j, hess f (center p) i j * ((p i).x a * (p j).y b)

lemma mixed_rule {p : D → Probe A B} {f : (D → ℝ) → ℝ}
    (h : Regular p f) (a : A) (b : B) :
    HasDerivAt (fun u => ∑ i, grad f (along p a b 0 u) i * (p i).tx a b u)
      (mixedGate p f a b) 0 := by
  have hy : HasDerivAt (along p a b 0) (fun j => (p j).y b) 0 :=
    hasDerivAt_pi.mpr (fun j => (p j).along_y a b)
  unfold mixedGate
  rw [← sum_add_distrib]
  refine HasDerivAt.fun_sum ?_
  intro i _
  have d := (chain (regular_grad h i) hy (along_zero p a b).symm).fun_mul ((p i).mixed a b)
  rw [(p i).tx_zero, along_zero, sum_mul, add_comm] at d
  simpa only [hess, mul_assoc, mul_left_comm, mul_comm] using d

def gate (p : D → Probe A B) (f : (D → ℝ) → ℝ) (h : Regular p f) : Probe A B where
  run a b t u := f (along p a b t u)
  tx a b u := ∑ i, grad f (along p a b 0 u) i * (p i).tx a b u
  v := f (center p)
  x a := ∑ i, grad f (center p) i * (p i).x a
  y b := ∑ i, grad f (center p) i * (p i).y b
  xy := mixedGate p f
  at_zero a b := by rw [along_zero]
  tx_zero a b := by simp only [along_zero,Probe.tx_zero]
  along_x a b u := chain (g := fun t => along p a b t u)
    (dg := fun i => (p i).tx a b u) (h.path a b u)
    (hasDerivAt_pi.mpr (fun i => (p i).along_x a b u)) rfl
  along_y a b := chain (g := along p a b 0) (dg := fun i => (p i).y b)
    (h.start.differentiableAt (by norm_num)) (hasDerivAt_pi.mpr (fun i => (p i).along_y a b))
    (along_zero p a b).symm
  mixed a b := mixed_rule h a b

end MultiTarget
#print axioms MultiTarget.gate
