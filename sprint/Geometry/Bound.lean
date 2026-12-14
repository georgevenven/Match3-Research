import Planar
import Normalized

/-!
Finite Match3 bounds using only existence of a convex Euclidean spectral
plane. These statements expose the exact geometric interface for replay
without rebuilding the all-field existence proof.
-/
noncomputable section
namespace MatchPrice
open Finset
open scoped Classical
variable {n l m r d k a b : ℕ} {I L F V : Type} [LinearOrder L] [Fintype I] [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {U : Finset L}

/-- Sparse degree of any matrix which is a nonvanishing low-rank weight
times disjointness on the full Boolean cube. -/
theorem completion_bound (hp : PlaneExists (AlgebraicClosure F))
    (u : Bits n → V) (v : Bits n → V →ₗ[F] F)
    (hr : Module.finrank F V ≤ r) (hd : d ≤ m) (hm : m ≤ n)
    (hc : (∑ i ∈ range (m-d), n.choose i) * r < n.choose m)
    (hne : ∀ x y, compatible safe x y → v y (u x) ≠ 0)
    (h : Factors (fun x y => R F n x y * v y (u x)) a b) :
    let L := (∑ i ∈ range (d+1), m.choose i) * (r*a)
    ((3:ℝ)^(m/2)) ^ (Real.sqrt 5 - 2) ≤ 4 * ((L:ℝ) * b)^2 :=
  degree_bound (.ofExists hp) (Face.remove u v hr hd hm hc hne h)

namespace Attention
variable (A : Attention (Tags.Rows n l) I L)

/-- No restriction on the table entries or embedding, but the rejection
bit must be computed exactly by the table sum. -/
theorem quartic (hp : PlaneExists (AlgebraicClosure F))
    (hn : 3 ≤ 2*n+1+l) (h : A.Fits U) {strict : Bool}
    (hc : A.ComputesReject strict k F) :
    let B := (2*n+1+l) * 2 * (#U * (2*(n+1))) ^ Fintype.card I
    ((3:ℝ)^(n/2)) ^ (Real.sqrt 5 - 2) ≤ 4 * ((↑(B^k):ℝ) * ↑(B^k))^2 :=
  degree_bound (.ofExists hp) (A.factors hn h hc)

/-- The second layer computes an exact quotient, with a low-rank
completion of its denominator on the disjoint pairs only. -/
theorem quartic_ratio (hp : PlaneExists (AlgebraicClosure F))
    (hn : 3 ≤ 2*n+1+l) (h : A.Fits U)
    {strict : Bool} {f g : Pay (Tags.Rows n l) I L F} (he : A.ComputesRatio strict f g)
    {u : Bits n → V} {v : Bits n → V →ₗ[F] F}
    (hz : A.Completes g u v) (hr : Module.finrank F V ≤ r) (hd : d ≤ m) (hm : m ≤ n)
    (hc : (∑ i ∈ range (m-d), n.choose i) * r < n.choose m) :
    let B := (2*n+1+l) * 2 * (#U * (2*(n+1))) ^ Fintype.card I
    let L := (∑ i ∈ range (d+1), m.choose i) * (r*B^2)
    ((3:ℝ)^(m/2)) ^ (Real.sqrt 5 - 2) ≤ 4 * ((L:ℝ) * ↑(B^2))^2 :=
  degree_bound (.ofExists hp) (A.ratio_factors hn h he hz hr hd hm hc)

end Attention
end MatchPrice

#print axioms MatchPrice.Tags.reject_quartic
#print axioms MatchPrice.Face.remove
#print axioms MatchPrice.PlaneData.ofExists
#print axioms MatchPrice.odd_bound
#print axioms MatchPrice.degree_bound
#print axioms MatchPrice.divisor_bound
#print axioms MatchPrice.completion_bound
#print axioms MatchPrice.Attention.quartic
#print axioms MatchPrice.Attention.quartic_ratio
