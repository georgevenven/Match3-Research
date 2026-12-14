import SmallSignal

/-!
The attention network accepts a real weight for each possible matrix entry.
The embedding at every row may add arbitrary smooth encodings of the entire
left and right inputs. In particular it may route the entries into their own
positions. Derivatives can be evaluated at any base matrices A and B.
-/
noncomputable section
namespace MultiTarget
open BatchTags Finset
variable {J I H : Type} [Fintype J] [Fintype I] [Fintype H] {n : ℕ}

theorem Block.smooth (M : Block J I H) : ContDiff ℝ 2 M.forward := by
  apply contDiff_pi.mpr
  intro r
  apply contDiff_pi.mpr
  intro i
  apply (M.act_smooth r i).comp
  apply contDiff_pi.mpr
  rintro (j|⟨h,j⟩)
  · exact (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (I → ℝ) r)
  have hpair (s : J) : ContDiff ℝ 2 (fun x : J → I → ℝ => Sum.elim (x r) (x s)) := by
    apply contDiff_pi.mpr
    rintro (k|k)
    · exact (contDiff_apply ℝ ℝ k).comp (contDiff_apply ℝ (I → ℝ) r)
    · exact (contDiff_apply ℝ ℝ k).comp (contDiff_apply ℝ (I → ℝ) s)
  change ContDiff ℝ 2 (fun x => M.head x r h j)
  unfold head
  apply ContDiff.div
  · exact ContDiff.sum fun s _ => ((M.score_smooth r h s).comp (hpair s)).exp.mul
      ((M.value_smooth r h s j).comp (hpair s))
  · exact ContDiff.sum fun s _ => ((M.score_smooth r h s).comp (hpair s)).exp
  · exact fun x => (sum_pos (fun s _ => Real.exp_pos _) ⟨r,mem_univ _⟩).ne'

theorem evaluate_smooth (F : ℕ → Block J I H) (D : ℕ) :
    ContDiff ℝ 2 (fun x => evaluate F x D) := by
  induction D with
  | zero => exact contDiff_id
  | succ j ih => exact (F j).smooth.comp ih

structure Source (n : ℕ) (J I : Type) where
  a : J → I → Mass n → ℝ
  b : J → I → Mass n → ℝ
  okA : ∀ r i, ContDiff ℝ 2 (a r i)
  okB : ∀ r i, ContDiff ℝ 2 (b r i)

namespace Source
variable (S : Source n J I)
def input (X Y : Mass n) : J → I → ℝ := fun r i => S.a r i X + S.b r i Y
def paths (x : Edge n) (A : Mass n) (t : ℝ) := A + light x t

omit [Fintype J] [Fintype H] [Fintype I] in
theorem path_smooth (x : Edge n) (A : Mass n) : ContDiff ℝ 2 (paths x A) := by
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ 2 (fun t : ℝ => A j + if j = x then t else 0)
  by_cases h : j = x
  · simp only [ite_eq_left h]; exact contDiff_const.add contDiff_id
  · simp only [ite_eq_right h]; exact contDiff_const

theorem path_zero (x : Edge n) (A : Mass n) : paths x A 0 = A := by
  ext j; simp [paths,light]

def sample (A B : Mass n) : State (Edge n) (Edge n) J I :=
  fun r i => {
    run := fun x y t u => S.a r i (paths x A t) + S.b r i (paths y B u)
    tx := fun x _ _ => deriv (S.a r i ∘ paths x A) 0
    v := S.a r i A + S.b r i B
    x := fun x => deriv (S.a r i ∘ paths x A) 0
    y := fun y => deriv (S.b r i ∘ paths y B) 0
    xy := fun _ _ => 0
    at_zero := by intro x y; rw [path_zero,path_zero]
    tx_zero := fun _ _ => rfl
    along_x := fun x y u =>
      (((S.okA r i).comp (path_smooth x A)).differentiable (by norm_num) 0).hasDerivAt.add_const _
    along_y := fun x y =>
      (((S.okB r i).comp (path_smooth y B)).differentiable (by norm_num) 0).hasDerivAt.const_add _
    mixed := fun _ _ => hasDerivAt_const _ _
  }

variable (F : ℕ → Block J I H) (D : ℕ) (r : Edge n → J) (o : Edge n → I)

def score : Assay n := fun X Y z => evaluate F (S.input X Y) D (r z) (o z)

theorem smooth : ContDiff ℝ 2 (Function.uncurry (S.score F D r o)) := by
  have h : ContDiff ℝ 2 (Function.uncurry S.input) :=
    contDiff_pi.mpr (fun j => contDiff_pi.mpr (fun i =>
      ((S.okA j i).comp contDiff_fst).add ((S.okB j i).comp contDiff_snd)))
  apply contDiff_pi.mpr
  intro z
  exact (contDiff_apply ℝ ℝ (o z)).comp ((contDiff_apply ℝ (I → ℝ) (r z)).comp
    ((evaluate_smooth F D).comp h))

def output (A B : Mass n) : Outputs n :=
  fun z => history F (S.sample A B) D (r z) (o z)

theorem path_run (A B : Mass n) (x y z : Edge n) (t u : ℝ) :
    (S.output F D r o A B z).run x y t u =
       S.score F D r o (paths x A t) (paths y B u) z :=
  congrFun (congrFun (trajectory F (S.sample A B) x y t u D) (r z)) (o z)

theorem samples : Samples (S.score F D r o) (S.output F D r o 0 0) := by
  intro a b z t u
  rw [path_run]; simp only [paths,zero_add]

open OAI.LinearAlgebra.SpectralBooks in
theorem budget (A B : Mass n) :
    tensorRank (mixedTensor (S.output F D r o A B)) ≤
      totalCost D (Fintype.card J) (Fintype.card I) (Fintype.card H) :=
  all_outputs F (S.sample A B) (fun _ _ _ _ => rfl) D _
    (fun z => read_self _ (r z) (o z))

theorem weighted_decision {θ : Edge n → ℝ} (h : Law (S.score F D r o) θ)
    (margin : ∀ i j k, StrongAt (S.score F D r o) θ i j k) :
    Quiet (mixedTensor (S.output F D r o 0 0)) ∧
    Active (mixedTensor (S.output F D r o 0 0)) := by
  have hc := (S.smooth F D r o).continuous
  have he := S.samples F D r o
  exact ⟨h.quiet hc he,fun i j k => h.live hc he (margin i j k)⟩

end Source
end MultiTarget
#print axioms MultiTarget.Block.smooth
#print axioms MultiTarget.Source.budget
#print axioms MultiTarget.Source.weighted_decision
