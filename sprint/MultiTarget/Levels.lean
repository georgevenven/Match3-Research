import Continuous
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Equal weighted counts give equal scores at a target. The response curve
is unknown and can be arbitrarily flat at zero. Its values at zero and one
have only to differ. Different targets can use different curves.
-/
noncomputable section
namespace MultiTarget.Levels
open Set BatchTags Finset Source
open scoped Classical
variable {n : ℕ} {F : Assay n}

def count (X Y : Mass n) (z : Edge n) : ℝ := ∑ k : Fin n, X (z.2,k) * Y (k,z.1)
def eye (n : ℕ) : Mass n := fun z => if z.1 = z.2 then 1 else 0
def fill (c : Edge n → ℝ) : Mass n := fun z => c z.swap

theorem eye_count (Y : Mass n) (z : Edge n) : count (eye n) Y z = Y z.swap := by
  simp [count,eye,ite_mul,Prod.swap]

theorem base (c : Edge n → ℝ) (z : Edge n) : count (eye n) (fill c) z = c z := by
  rw [eye_count]
  rfl

def Same (F : Assay n) : Prop :=
  ∀ X Y X' Y' : Mass n,
    (∀ x, 0 ≤ X x) → (∀ y, 0 ≤ Y y) → (∀ x, 0 ≤ X' x) → (∀ y, 0 ≤ Y' y) →
    ∀ z, count X Y z = count X' Y' z → F X Y z = F X' Y' z

def curve (F : Assay n) (z : Edge n) (t : ℝ) := F (eye n) (fun _ => t) z

def Distinguish (F : Assay n) : Prop := ∀ z, curve F z 0 ≠ curve F z 1

theorem curve_smooth (hc : ContDiff ℝ 2 (Function.uncurry F)) (z : Edge n) :
    ContDiff ℝ 2 (curve F z) :=
  (contDiff_apply ℝ ℝ z).comp (hc.comp (contDiff_const.prodMk
    (contDiff_pi.mpr (fun _ => contDiff_id))))

theorem single_level (h : Same F) {X Y : Mass n}
    (hx : ∀ x, 0 ≤ X x) (hy : ∀ y, 0 ≤ Y y) (z : Edge n) :
    F X Y z = curve F z (count X Y z) := by
  apply h X Y (eye n) (fun _ => count X Y z) hx hy
  · intro i; simp [eye]; split <;> norm_num
  · intro i; exact sum_nonneg fun k _ => mul_nonneg (hx _) (hy _)
  · rw [eye_count]

theorem slope (hd : Distinguish F) (hc : ContDiff ℝ 2 (Function.uncurry F)) (z : Edge n) :
    ∃ v ∈ Ioo (0:ℝ) 1, deriv (curve F z) v ≠ 0 := by
  have hf := curve_smooth hc z
  obtain ⟨v,hv,e⟩ := exists_deriv_eq_slope (curve F z) zero_lt_one
    hf.continuous.continuousOn (hf.differentiable (by norm_num)).differentiableOn
  exact ⟨v,hv,by rw [e,sub_zero,div_one]; exact sub_ne_zero.mpr (hd z).symm⟩

def xTerm (Y : Mass n) (x z : Edge n) := count (light x 1) Y z
def yTerm (X : Mass n) (y z : Edge n) := count X (light y 1) z
def mixed (x y z : Edge n) : ℝ := if good x y z then 1 else 0

theorem light_count (x y z : Edge n) : count (light x 1) (light y 1) z = mixed x y z := by
  unfold count mixed
  by_cases h : good x y z
  · rw [ite_eq_left h]
    rw [sum_eq_single x.2]
    · obtain ⟨h₁,h₂,h₃⟩ := h
      have h₄ : (x.2,z.1) = y := Prod.ext h₁ h₂.symm
      simp [light,h₃,h₄]
    · intro k _ e
      have h' : (z.2,k) ≠ x := fun h => e (congrArg Prod.snd h)
      simp [light,h']
    · simp
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro k _
    unfold light
    split <;> split <;> try simp
    rename_i e₁ e₂
    exact (h (by rw [← e₁,← e₂]; exact ⟨rfl,rfl,rfl⟩)).elim

theorem expand (X Y : Mass n) (x y z : Edge n) (t u : ℝ) :
    count (paths x X t) (paths y Y u) z =
      (count X Y z + yTerm X y z * u) + (xTerm Y x z + mixed x y z * u) * t := by
  rw [← light_count]
  unfold xTerm yTerm count
  simp only [paths,Pi.add_apply,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  unfold light
  split_ifs <;> ring

theorem regular_scalar {p : Probe (Edge n) (Edge n)} {g : ℝ → ℝ}
    {c α β γ : ℝ} (hc : ContDiff ℝ 2 g) {x y : Edge n}
    (he : ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      p.run x y t u = g ((c + β*u) + (α + γ*u)*t)) :
    p.xy x y = deriv g c * γ + deriv (deriv g) c * α * β := by
  have hd := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num) 0
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  have aff (a b : ℝ) : HasDerivAt (fun t => a + b*t) b 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul b).const_add a
  have hp (u : ℝ) (hu : 0 ≤ u) :
      p.tx x y u = deriv g (c + β*u) * (α + γ*u) := by
    have hf := ((hc.differentiable (by norm_num) (c + β*u)).hasDerivAt).comp_of_eq (0:ℝ)
      (aff (c + β*u) (α + γ*u)) (by ring)
    exact hd.eq_deriv _ (p.along_x x y u).hasDerivWithinAt
      (hf.hasDerivWithinAt.congr_of_mem (fun t h => he t u h.1 hu) ⟨le_rfl,zero_le_one⟩)
  have hdg : ContDiff ℝ 1 (deriv g) := (show ContDiff ℝ (1+1) g from hc).deriv'
  have hv := ((hdg.differentiable (by norm_num) c).hasDerivAt).comp_of_eq (0:ℝ)
    (aff c β) (by ring)
  have h₁ := hv.fun_mul (aff α γ)
  have h₂ := hd.eq_deriv _ (p.mixed x y).hasDerivWithinAt
    (h₁.hasDerivWithinAt.congr_of_mem (fun t h => hp t h.1) ⟨le_rfl,zero_le_one⟩)
  rw [h₂]; simp only [Function.comp_apply,mul_zero,add_zero]; ring

end MultiTarget.Levels
#print axioms MultiTarget.Levels.light_count
#print axioms MultiTarget.Levels.regular_scalar
#print axioms MultiTarget.Levels.slope
