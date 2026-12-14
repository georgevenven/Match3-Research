import Simultaneous
import OAI.LinearAlgebra.MatrixExponent.Rectangle.Weights

/-!
Allow arbitrary nonzero gains on the matching triples. We can even subtract
a shared structured background, at its true tensor rank cost. This does not
license arbitrary Boolean thresholding or dissipation of all responses.
-/
noncomputable section
namespace MultiTarget
open OAI.MatrixMultiplication.Foundation OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.MatrixExponent.Rectangle
open BatchTags
variable {A B C J I : Type} {D n d : ℕ}

abbrev Signals (n : ℕ) := Tensor ℝ (Edge n) (Edge n) (Edge n)
abbrev Gains (n : ℕ) := Fin n → Fin n → Fin n → ℝ

def gains (T : Signals n) : Gains n := fun i j k => T (i,k) (k,j) (j,i)
def Quiet (T : Signals n) : Prop := ∀ a b z, ¬good a b z → T a b z = 0
def Active (T : Signals n) : Prop := ∀ i j k, gains T i j k ≠ 0

theorem weighted_rank {T : Signals n} (hz : Quiet T) :
    WeightedRankLE (gains T) (tensorRank T) := by
  obtain ⟨a,b,c,h⟩ := rankAtMost_tensorRank T
  refine ⟨a,b,fun l z => c l z.swap, ?_⟩
  intro x y z
  have h₁ : ∑ l, a l x * b l y * c l z.swap = T x y z.swap :=
    (congrFun (congrFun (congrFun h x) y) z.swap).symm
  rw [h₁]
  split
  · rename_i ha
    obtain ⟨h₁,h₂,h₃⟩ := ha
    unfold gains
    rw [Prod.mk.eta, show (x.2,y.2) = y from Prod.ext h₂ rfl,
      show (y.2,x.1) = z.swap from Prod.ext h₃ h₁]
  · rename_i ha
    exact hz _ _ _ (fun ⟨h₁,h₂,h₃⟩ => ha ⟨h₃.symm,h₁,h₂⟩)

theorem rank_residual [Fintype A] [Fintype B] (T U : Tensor ℝ A B C) :
    tensorRank (fun a b c => T a b c - U a b c) ≤ tensorRank T + tensorRank U := by
  obtain ⟨a,b,c,ht⟩ := rankAtMost_tensorRank T
  obtain ⟨p,q,r,hu⟩ := (rankAtMost_tensorRank U).scale (-1)
  have h := Tensor.rankAtMost_sum_rankOne (Sum.elim a p) (Sum.elim b q) (Sum.elim c r)
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at h
  have tt (x : A) (y : B) (z : C) :
      (∑ i, Tensor.rankOne (a i) (b i) (c i) x y z) = T x y z :=
    (congrFun (congrFun (congrFun ht x) y) z).symm
  have uu (x : A) (y : B) (z : C) :
      (∑ i, Tensor.rankOne (p i) (q i) (r i) x y z) = -1 * U x y z :=
    (congrFun (congrFun (congrFun hu x) y) z).symm
  simpa only [tt,uu,neg_one_mul,sub_eq_add_neg] using tensorRank_le_of_rankAtMost h

theorem signature {T : Signals n} (strict : Bool) (d : ℕ) :
    (∀ a b z, T a b z ≠ 0 ↔ acceptsAt d strict a b z) ↔ Quiet T ∧ Active T := by
  have he : ∀ a b z : Edge n, acceptsAt d strict a b z ↔ good a b z :=
    fun a b z => (quartic_batch (d := d) (single a) (single b) strict z).trans
      (product_single a b z)
  simp_rw [he]
  constructor
  · intro h
    exact ⟨fun a b z hbad => Classical.byContradiction (fun h' => hbad ((h a b z).mp h')),
      fun i j k => (h (i,k) (k,j) (j,i)).mpr ⟨rfl,rfl,rfl⟩⟩
  · rintro ⟨hz,ha⟩ a b z
    constructor
    · exact fun h => Classical.byContradiction (fun h' => h (hz _ _ _ h'))
    · rintro ⟨h₁,h₂,h₃⟩
      have h := ha a.1 b.2 a.2
      unfold gains at h
      rw [Prod.mk.eta, show (a.2,b.2) = b from Prod.ext h₁ rfl,
        show (b.2,a.1) = z from Prod.ext h₂ h₃.symm] at h
      exact h

theorem residual_budget [Fintype J] [Fintype I]
    {X : State (Edge n) (Edge n) J I} (run : Run D X)
    {Y : Outputs n} (read : ∀ z, LinearRead X (Y z)) (E : Signals n) :
    tensorRank (fun a b z => (Y z).xy a b - E a b z) ≤
      3 * D * Fintype.card J * Fintype.card I ^ 2 + tensorRank E :=
  (rank_residual (mixedTensor Y) E).trans (Nat.add_le_add_right (joint_rank run Y read) _)

end MultiTarget
#print axioms MultiTarget.weighted_rank
#print axioms MultiTarget.signature
#print axioms MultiTarget.residual_budget
