import Levels

/-!
A discrete correctness assumption and one continuous invariance assumption.
The latter says only that the weighted count determines the score, target by
target. All targets can be moved to useful points in a single forward pass
by fixing the left matrix to be the identity and choosing the right entries.
-/
noncomputable section
namespace MultiTarget.Levels
open BatchTags Source Finset
open OAI.MatrixMultiplication.Foundation OAI.LinearAlgebra.SpectralBooks
open scoped Classical
variable {n d : ℕ} {F : Assay n} {strict : Bool} {θ : Edge n → ℝ}

def indicator (X : Edge n → Bool) : Mass n := fun x => if X x then 1 else 0

def Discrete (F : Assay n) (θ : Edge n → ℝ) (d : ℕ) (strict : Bool) :=
  let M := (Fintype.card (Rows n d))^4
  ∀ (X Y : Edge n → Bool) z, θ z < F (indicator X) (indicator Y) z ↔
    MatchPrice.Tags.Accept M strict (tokens d M X Y) (target d z)

theorem Discrete.distinguish (h : Discrete F θ d strict) : Distinguish F := by
  let I : Edge n → Bool := fun x => decide (x.1 = x.2)
  have e : indicator I = eye n := by ext x; simp [indicator,I,eye]
  intro z
  have h₀ := (h I (fun _ => false) z).trans (quartic_batch (d := d) I (fun _ => false) strict z)
  have h₁ := (h I (fun _ => true) z).trans (quartic_batch (d := d) I (fun _ => true) strict z)
  rw [e] at h₀ h₁
  rw [show indicator (n := n) (fun _ => false) = (fun _ => 0) by funext x; simp [indicator]] at h₀
  rw [show indicator (n := n) (fun _ => true) = (fun _ => 1) by funext x; simp [indicator]] at h₁
  have lo : ¬ θ z < curve F z 0 := by
    simpa [product,curve] using h₀
  have hi : θ z < curve F z 1 := by
    have hh := h₁.mpr ⟨z.2,by simp [I],rfl⟩
    simpa [curve] using hh
  exact (lt_of_le_of_lt (le_of_not_gt lo) hi).ne

def correction (F : Assay n) (c : Edge n → ℝ) : Signals n :=
  fun x y z =>
    deriv (deriv (curve F z)) (c z) * xTerm (fill c) x z * yTerm (eye n) y z

theorem correction_cost (F : Assay n) (c : Edge n → ℝ) :
    tensorRank (correction F c) ≤ n^2 := by
  let a := fun (z x : Edge n) => deriv (deriv (curve F z)) (c z) * xTerm (fill c) x z
  let b := fun (z y : Edge n) => yTerm (eye n) y z
  let u := fun (z w : Edge n) => if z = w then (1:ℝ) else 0
  have e : correction F c = fun x y w => ∑ z, Tensor.rankOne (a z) (b z) (u z) x y w := by
    funext x y w
    simp [Tensor.rankOne,a,b,u,correction,mul_ite]
  rw [e]
  have h := tensorRank_le_of_rankAtMost (Tensor.rankAtMost_sum_rankOne a b u)
  simpa only [Edge,Fintype.card_prod,Fintype.card_fin,sq] using h

lemma plus_nonneg {X : Mass n} (h : ∀ x, 0 ≤ X x) (a : Edge n) {t : ℝ} (ht : 0 ≤ t) :
    ∀ i, 0 ≤ paths a X t i := fun i => add_nonneg (h i) (light_nonneg a ht i)

theorem identify {P : Outputs n} {c : Edge n → ℝ} (hc : ∀ z, 0 ≤ c z)
    (h : Same F) (hf : ContDiff ℝ 2 (Function.uncurry F))
    (hp : ∀ x y z t u, (P z).run x y t u =
      F (paths x (eye n) t) (paths y (fill c) u) z) (x y z : Edge n) :
    mixedTensor P x y z - correction F c x y z = deriv (curve F z) (c z) * mixed x y z := by
  have hA : ∀ j, 0 ≤ eye n j := by intro j; unfold eye; split <;> norm_num
  have hB : ∀ j, 0 ≤ fill c j := fun j => hc _
  have h₀ := regular_scalar (p := P z) (x := x) (y := y)
    (α := xTerm (fill c) x z) (β := yTerm (eye n) y z) (γ := mixed x y z)
    (c := c z) (curve_smooth hf z) (by
      intro t u ht hu
      rw [hp,single_level h (plus_nonneg hA x ht) (plus_nonneg hB y hu),expand,base])
  unfold mixedTensor correction
  rw [h₀,add_sub_cancel_right]

variable {J I H : Type} [Fintype J] [Fintype I] [Fintype H]

theorem count_rank (S : Source n J I) (G : ℕ → Block J I H) (D : ℕ)
    (r : Edge n → J) (o : Edge n → I)
    (solve : Discrete (S.score G D r o) θ d strict) (inv : Same (S.score G D r o)) :
    ∃ T : Signals n, Quiet T ∧ Active T ∧ tensorRank T ≤
      totalCost D (Fintype.card J) (Fintype.card I) (Fintype.card H) + n^2 := by
  have hf := S.smooth G D r o
  choose c hc hd using slope solve.distinguish hf
  let P := S.output G D r o (eye n) (fill c)
  let E := correction (S.score G D r o) c
  have he (x y z : Edge n) : mixedTensor P x y z - E x y z =
      deriv (curve (S.score G D r o) z) (c z) * mixed x y z :=
    identify (fun i => (hc i).1.le) inv hf (S.path_run G D r o _ _) x y z
  refine ⟨fun x y z => mixedTensor P x y z - E x y z,?_,?_,?_⟩
  · intro x y z h
    dsimp only
    rw [he,mixed,ite_eq_right h,mul_zero]
  · intro i j k
    unfold gains
    dsimp only
    rw [he,mixed,ite_eq_left (show good (i,k) (k,j) (j,i) from ⟨rfl,rfl,rfl⟩),mul_one]
    exact hd _
  · exact (rank_residual (mixedTensor P) E).trans
      (Nat.add_le_add (S.budget G D r o _ _) (correction_cost _ _))

end MultiTarget.Levels
#print axioms MultiTarget.Levels.Discrete.distinguish
#print axioms MultiTarget.Levels.count_rank
