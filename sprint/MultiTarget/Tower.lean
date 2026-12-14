import PairStep
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
Uniform-width runs with an optional arbitrary linear mix and fresh independent
inputs between nonlinear stages. The derivative budget is shared by all rows
and coordinates.
-/
noncomputable section
namespace MultiTarget
open Finset Set
variable {A B J I : Type} [Fintype J] [Fintype I]

def LinearRead (X : State A B J I) (p : Probe A B) : Prop :=
  ∃ c : J → I → ℝ, ∀ a b, p.xy a b = ∑ r, ∑ i, c r i * (X r i).xy a b

lemma read_fits {L : Type} [Fintype L] {P : Bank A B L} {X : State A B J I}
    (h : ∀ r i, P.Fits (X r i).xy) {p : Probe A B} (hp : LinearRead X p) :
    P.Fits p.xy := by
  obtain ⟨c,hc⟩ := hp
  rw [show p.xy = fun a b => ∑ r, ∑ i, c r i * (X r i).xy a b from funext (fun a => funext (hc a))]
  exact Bank.fits_sum (fun r => Bank.fits_sum (fun i => (h r i).scale (c r i)))

theorem read_self (X : State A B J I) (r : J) (i : I) : LinearRead X (X r i) := by
  classical
  refine ⟨fun s k => if r = s then (if i = k then 1 else 0) else 0, ?_⟩
  intro a b
  simp [ite_mul]

/-- Pairwise stages are charged once each. Local readouts that introduce no new
    mixed derivatives can be included for free. -/
inductive Run : ℕ → State A B J I → Prop
  | start (X : State A B J I) (empty : ∀ r i a b, (X r i).xy a b = 0) : Run 0 X
  | step {d : ℕ} {X : State A B J I} (pre : Run d X) (F : Rule J I I)
      (h : Admissible X F) : Run (d+1) (layer X F h)
  | mix {d : ℕ} {X Y : State A B J I} (pre : Run d X)
      (h : ∀ r i, LinearRead X (Y r i)) : Run d Y

theorem run_budget {d : ℕ} {X : State A B J I} (run : Run d X) :
    Cost X (3 * d * Fintype.card J * Fintype.card I ^ 2) := by
  induction run with
  | start X h =>
    simp only [mul_zero,zero_mul]
    exact independent X h
  | @step d X pre F h ih =>
    rw [show 3 * (d+1) * Fintype.card J * Fintype.card I ^ 2 =
        3 * d * Fintype.card J * Fintype.card I ^ 2 + Fintype.card J *
        (Fintype.card I ^ 2 + 2 * Fintype.card I * Fintype.card I) by ring]
    exact cost_layer ih F h
  | @mix d X Y pre h ih =>
    obtain ⟨L,inst,P,hL,hP⟩ := ih
    exact ⟨L,inst,P,hL,fun r i => read_fits hP (h r i)⟩

/-- Equality on any small nonnegative square suffices. No assumption at
    negative amplitudes or on jointly dense inputs is used. -/
theorem Probe.calibrated_right (p : Probe A B) (a : A) (b : B) (c ε : ℝ)
    (he : 0 < ε) (h : ∀ t ∈ Icc 0 ε, ∀ u ∈ Icc 0 ε, p.run a b t u = c*t*u) :
    p.xy a b = c := by
  have h₀ : (0:ℝ) ∈ Icc 0 ε := ⟨le_rfl,he.le⟩
  have hd := uniqueDiffOn_Icc he 0 h₀
  have ht : ∀ u ∈ Icc 0 ε, p.tx a b u = c*u := by
    intro u hu
    have hu' : HasDerivAt (fun t : ℝ => c*t*u) (c*u) 0 := by
      simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul c).mul_const u
    exact hd.eq_deriv _ (p.along_x a b u).hasDerivWithinAt
      (hu'.hasDerivWithinAt.congr_of_mem (fun t h' => h t h' u hu) h₀)
  have he' : HasDerivAt (fun u : ℝ => c*u) c 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul c
  exact hd.eq_deriv _ (p.mixed a b).hasDerivWithinAt (he'.hasDerivWithinAt.congr_of_mem ht h₀)

end MultiTarget
#print axioms MultiTarget.run_budget
#print axioms MultiTarget.Probe.calibrated_right
