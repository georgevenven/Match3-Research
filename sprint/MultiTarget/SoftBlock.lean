import Simultaneous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
The actual sum of exp(score) times value divided by the sum of exp(score),
with several heads, arbitrary real, smooth pair functions, and arbitrary
smooth postprocessing. Denominators are proved positive on every trajectory.
-/
noncomputable section
namespace MultiTarget
open Finset
open scoped Classical

abbrev Packed (I H : Type) := I ⊕ (H × Option I)
abbrev Visible (I H : Type) := I ⊕ (H × I)

structure Block (J I H : Type) [Fintype I] [Fintype H] where
  score : J → H → J → ((I ⊕ I) → ℝ) → ℝ
  value : J → H → J → I → ((I ⊕ I) → ℝ) → ℝ
  act : J → I → (Visible I H → ℝ) → ℝ
  score_smooth : ∀ r h s, ContDiff ℝ 2 (score r h s)
  value_smooth : ∀ r h s i, ContDiff ℝ 2 (value r h s i)
  act_smooth : ∀ r i, ContDiff ℝ 2 (act r i)

namespace Block
variable {A B I H J : Type} [Fintype I] [Fintype H]
variable (M : Block J I H)

def raw : Rule J I (Packed I H)
 | r, .inl i, s, u => if r = s then u (.inl i) else 0
 | r, .inr (h,none), s, u => Real.exp (M.score r h s u)
 | r, .inr (h,some i), s, u => Real.exp (M.score r h s u) * M.value r h s i u

theorem raw_ok (X : State A B J I) : Admissible X M.raw := by
  intro r o s
  apply regular_of_smooth
  rcases o with i|⟨h,_|i⟩
  · change ContDiff ℝ 2 (fun u : (I ⊕ I) → ℝ => if r = s then u (.inl i) else 0)
    by_cases e : r = s
    · simp only [ite_eq_left e]
      exact contDiff_apply ℝ ℝ _
    · simp only [ite_eq_right e]
      exact contDiff_const
  · exact (M.score_smooth r h s).exp
  · exact (M.score_smooth r h s).exp.mul (M.value_smooth r h s i)

def unpack (u : (Packed I H ⊕ Packed I H) → ℝ) : Visible I H → ℝ
 | .inl i => u (.inl (.inl i))
 | .inr (h,i) => u (.inl (.inr (h,some i))) / u (.inl (.inr (h,none)))

theorem unpack_ok {u : (Packed I H ⊕ Packed I H) → ℝ}
    (hp : ∀ h, 0 < u (.inl (.inr (h,none)))) :
    ContDiffAt ℝ 2 unpack u := by
  apply contDiffAt_pi.mpr
  rintro (i|⟨h,i⟩)
  · exact contDiffAt_apply ℝ ℝ _ _
  · exact (contDiffAt_apply ℝ ℝ _ _).div (contDiffAt_apply ℝ ℝ _ _) (hp h).ne'

def localRule : Rule J (Packed I H) I := fun r i s u =>
  if r = s then M.act r i (unpack u) else 0

lemma local_ok (r s : J) (i : I) {u : (Packed I H ⊕ Packed I H) → ℝ}
    (hp : ∀ h, 0 < u (.inl (.inr (h,none)))) : ContDiffAt ℝ 2 (M.localRule r i s) u := by
  change ContDiffAt ℝ 2 (fun v => if r = s then M.act r i (unpack v) else 0) u
  by_cases e : r = s
  · simp only [ite_eq_left e]
    exact (M.act_smooth r i).contDiffAt.comp u (unpack_ok hp)
  · simp only [ite_eq_right e]
    exact contDiffAt_const

variable [Fintype J]

def first (X : State A B J I) := layer X M.raw (M.raw_ok X)

theorem post_ok (X : State A B J I) : Admissible (M.first X) M.localRule := by
  intro r i s
  constructor
  · apply M.local_ok
    intro h
    change 0 < ∑ j, Real.exp (M.score r h j (center (pair X r j)))
    exact sum_pos (fun j _ => Real.exp_pos _) ⟨r,mem_univ _⟩
  · intro a b u
    apply ContDiffAt.differentiableAt (n := 2) _ (by norm_num)
    apply M.local_ok
    intro h
    change 0 < ∑ j, Real.exp (M.score r h j (along (pair X r j) a b 0 u))
    exact sum_pos (fun j _ => Real.exp_pos _) ⟨r,mem_univ _⟩

def applyBlock (X : State A B J I) := layer (M.first X) M.localRule (M.post_ok X)

def head (x : J → I → ℝ) (r : J) (h : H) (i : I) :=
  (∑ s, Real.exp (M.score r h s (Sum.elim (x r) (x s))) *
    M.value r h s i (Sum.elim (x r) (x s))) /
  ∑ s, Real.exp (M.score r h s (Sum.elim (x r) (x s)))

def forward (x : J → I → ℝ) (r : J) (i : I) :=
  M.act r i (Sum.elim (x r) (fun p => M.head x r p.1 p.2))

omit [Fintype I] [Fintype J] in
theorem pair_along (X : State A B J I) (r s : J) (a : A) (b : B) (t u : ℝ) :
    along (pair X r s) a b t u = Sum.elim (fun i => (X r i).run a b t u)
      (fun i => (X s i).run a b t u) := by
  funext i
  cases i <;> rfl

theorem output (X : State A B J I) (a : A) (b : B) (t u : ℝ) (r : J) (i : I) :
    (M.applyBlock X r i).run a b t u =
      M.forward (fun s j => (X s j).run a b t u) r i := by
  change (∑ s, M.localRule r i s (along (pair (M.first X) r s) a b t u)) = _
  unfold forward
  simp only [localRule,sum_ite_eq,mem_univ,ite_true]
  apply congrArg (M.act r i)
  funext c
  rcases c with j|⟨h,j⟩
  · change (∑ s, if r = s then (X r j).run a b t u else 0) = _
    simp
  · change ((∑ s, Real.exp (M.score r h s (along (pair X r s) a b t u)) *
        M.value r h s j (along (pair X r s) a b t u)) /
        ∑ s, Real.exp (M.score r h s (along (pair X r s) a b t u))) = _
    simp only [pair_along, Sum.elim_inr,head]

end Block
end MultiTarget
#print axioms MultiTarget.Block.output
