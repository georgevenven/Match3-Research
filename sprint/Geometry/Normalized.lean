import Attention
import Face

/-!
An exact normalized output. The second layer uses the target's own
first-layer record and the current sender's first-layer record for each
numerator or denominator term. The conditions on its denominator are
only imposed on the rejection inputs of a single embedded instance.
-/
noncomputable section
namespace MatchPrice.Attention
open Finset Tags
open scoped Classical
variable {n l m r d : ℕ} {I L F V : Type} [LinearOrder L] [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {U : Finset L} (A : Attention (Rows n l) I L)

abbrev Local (I L : Type) := ℕ × (I → L)
abbrev Pay (J I L F : Type) := J → Local I L → Local I L → F

def total (f : Pay (Rows n l) I L F) (w : Rows n l → ℕ) : F :=
  ∑ j, f j (A.data w (goal n l)) (A.data w j)

/-- Any such sum is a sum of tables on two records. -/
theorem total_tables (hn : 3 ≤ 2*n+1+l) (h : A.Fits U)
    (f : Pay (Rows n l) I L F) :
    Tables (fun j => (A.rows hn h j).record) 2 (fun x y => A.total f (input x y)) := by
  refine ⟨fun z v => if z 0 = goal n l then
    f (z 1) (recover (z 0) (v 0)) (recover (z 1) (v 1)) else 0, ?_⟩
  intro x y
  rw [← (finTwoArrowEquiv (Rows n l)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [recover_eq]
  rw [sum_eq_single (goal n l)]
  · simp [finTwoArrowEquiv,total]
  · intro i _ hi
    simp [finTwoArrowEquiv,hi]
  · simp

def ComputesRatio (strict : Bool) (f g : Pay (Rows n l) I L F) : Prop :=
  ∀ w : Rows n l → ℕ, (∀ j, w j < (2*n+1+l)^4) →
    A.total g w ≠ 0 ∧ A.total f w / A.total g w =
      bit F (¬Accept ((2*n+1+l)^4) strict w (goal n l))

/-- On disjoint pairs the normalizer has a rank-r completion. Its
behavior at intersecting pairs is completely free. -/
def Completes (g : Pay (Rows n l) I L F)
    (u : (Fin n → Bool) → V) (v : (Fin n → Bool) → V →ₗ[F] F) : Prop :=
  ∀ x y, (∀ i, x i = false ∨ y i = false) →
    A.total g (input x y) = v y (u x)

omit [FiniteDimensional F V] in
theorem ratio_weighted [Fintype I] (hn : 3 ≤ 2*n+1+l) (h : A.Fits U)
    {strict : Bool} {f g : Pay (Rows n l) I L F} (he : A.ComputesRatio strict f g)
    {u : (Fin n → Bool) → V} {v : (Fin n → Bool) → V →ₗ[F] F}
    (hz : A.Completes g u v) :
    let B := (2*n+1+l) * 2 * (#U * (2*(n+1))) ^ Fintype.card I
    (∀ x y, (∀ i, x i = false ∨ y i = false) → v y (u x) ≠ 0) ∧
    Factors (fun x y => bit F (∀ i, x i = false ∨ y i = false) * v y (u x)) (B^2) (B^2) := by
  have hne (x y) (hy : ∀ i, x i = false ∨ y i = false) : v y (u x) ≠ 0 := by
    rw [← hz x y hy]
    exact (he _ (input_range hn x y)).1
  have eq (x y) : A.total f (input x y) =
      bit F (∀ i, x i = false ∨ y i = false) * v y (u x) := by
    obtain ⟨he₁,he₂⟩ := he _ (input_range hn x y)
    have heq : (¬Accept ((2*n+1+l)^4) strict (input x y) (goal n l)) ↔
        ∀ i, x i = false ∨ y i = false := reject_quartic hn strict x y
    rw [(div_eq_iff he₁).mp he₂,bit_iff _ _ heq]
    by_cases hy : ∀ i, x i = false ∨ y i = false
    · rw [hz _ _ hy]
    · simp [bit,hy]
  refine ⟨hne,?_⟩
  have hh := read_cost (n := n) (A.rows hn h) (by simp) (A.total_tables hn h f)
  simpa only [eq,Tags.size,Fintype.card_bool] using hh

theorem ratio_factors [Fintype I] (hn : 3 ≤ 2*n+1+l) (h : A.Fits U)
    {strict : Bool} {f g : Pay (Rows n l) I L F} (he : A.ComputesRatio strict f g)
    {u : (Fin n → Bool) → V} {v : (Fin n → Bool) → V →ₗ[F] F}
    (hz : A.Completes g u v) (hr : Module.finrank F V ≤ r) (hd : d ≤ m) (hm : m ≤ n)
    (hc : (∑ i ∈ range (m-d), n.choose i) * r < n.choose m) :
    let B := (2*n+1+l) * 2 * (#U * (2*(n+1))) ^ Fintype.card I
    Factors (fun x y : Fin m → Bool => bit F (∀ i, x i = false ∨ y i = false))
      ((∑ i ∈ range (d+1), m.choose i) * (r*B^2)) (B^2) := by
  obtain ⟨hne,hw⟩ := A.ratio_weighted hn h he hz
  exact Face.remove u v hr hd hm hc hne hw

end MatchPrice.Attention
