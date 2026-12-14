import Explicit
import OAI.LinearAlgebra.SpectralBooks.EveryField

/-! Apply the spectral-plane theorem. No appeal to an external linear circuit conjecture. -/
noncomputable section
namespace MatchPrice
open OAI.LinearAlgebra.SpectralBooks
open Finset

def spectralData (F : Type) [Field F] : PlaneData F :=
  .ofExists (matrix_spectral_plane F)

variable {F : Type} [Field F] {n a b k r : ℕ}
  {J S I L : Type} [Fintype J] [Fintype S] [Fintype I] [LinearOrder L] {U : Finset L}

theorem disjointness_bound (h : Factors (R F n) a b) :
    ((3:ℝ)^(n/2)) ^ (Real.sqrt 5 - 2) ≤ 4 * ((a:ℝ)*b)^2 :=
  degree_bound (spectralData _) h

theorem disjointness_bound_odd (hp : (2:F) ≠ 0) (h : Factors (R F n) a b) :
    ((2:ℝ)^n) ^ (Real.sqrt 5 - 2) ≤ 4 * ((a:ℝ)*b)^2 :=
  odd_bound (spectralData _) hp h

theorem reads_bound (T : J → RowRead (Bits n) (Bits n) S I L U)
    (h : Tables (fun j => (T j).record) k (R F n)) :
    let B := Fintype.card J * Fintype.card S * (#U * (2*(n+1))) ^ Fintype.card I
    ((3:ℝ)^(n/2)) ^ (Real.sqrt 5 - 2) ≤ 4 * ((↑(B^k):ℝ) * ↑(B^k))^2 :=
  table_bound (spectralData _) T h


variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {l m d : ℕ}

theorem arbitrary_completion (u : Bits n → V) (v : Bits n → V →ₗ[F] F)
    (hr : Module.finrank F V ≤ r) (hd : d ≤ m) (hm : m ≤ n)
    (hc : (∑ i ∈ range (m-d), n.choose i) * r < n.choose m)
    (hne : ∀ x y, compatible safe x y → v y (u x) ≠ 0)
    (h : Factors (fun x y => R F n x y * v y (u x)) a b) :
    let L := (∑ i ∈ range (d+1), m.choose i) * (r*a)
    ((3:ℝ)^(m/2)) ^ (Real.sqrt 5 - 2) ≤ 4 * ((L:ℝ) * b)^2 :=
  completion_bound (matrix_spectral_plane _) u v hr hd hm hc hne h

namespace Attention
variable (A : Attention (Tags.Rows n l) I L)

theorem quartic_tables_bound (hn : 3 ≤ 2*n+1+l) (h : A.Fits U)
    {strict : Bool} (hc : A.ComputesReject strict k F) :
    let B := (2*n+1+l) * 2 * (#U * (2*(n+1))) ^ Fintype.card I
    ((3:ℝ)^(n/2)) ^ (Real.sqrt 5 - 2) ≤ 4 * ((↑(B^k):ℝ) * ↑(B^k))^2 :=
  A.quartic (matrix_spectral_plane _) hn h hc

theorem quartic_mean_bound (hn : 3 ≤ 2*n+1+l) (h : A.Fits U)
    {strict : Bool} {f g : Pay (Tags.Rows n l) I L F} (he : A.ComputesRatio strict f g)
    {u : Bits n → V} {v : Bits n → V →ₗ[F] F}
    (hz : A.Completes g u v) (hr : Module.finrank F V ≤ r) (hd : d ≤ m) (hm : m ≤ n)
    (hc : (∑ i ∈ range (m-d), n.choose i) * r < n.choose m) :
    let B := (2*n+1+l) * 2 * (#U * (2*(n+1))) ^ Fintype.card I
    let L := (∑ i ∈ range (d+1), m.choose i) * (r*B^2)
    ((3:ℝ)^(m/2)) ^ (Real.sqrt 5 - 2) ≤ 4 * ((L:ℝ) * ↑(B^2))^2 :=
  A.quartic_ratio (matrix_spectral_plane _) hn h he hz hr hd hm hc

theorem quartic_mean_explicit (hn : 3 ≤ 2*n+1+l) (h : A.Fits U)
    {strict : Bool} {f g : Pay (Tags.Rows n l) I L F} (he : A.ComputesRatio strict f g)
    {u : Bits n → V} {v : Bits n → V →ₗ[F] F}
    (hz : A.Completes g u v) (hr : Module.finrank F V ≤ r) :
    let B := (2*n+1+l) * 2 * (#U * (2*(n+1))) ^ Fintype.card I
    2^(n/384) ≤ 2*r*B^4 :=
  A.quartic_explicit (matrix_spectral_plane _) hn h he hz hr

end Attention

theorem weighted_disjointness (u : Bits n → V) (v : Bits n → V →ₗ[F] F)
    (hr : Module.finrank F V ≤ r)
    (hne : ∀ x y, compatible safe x y → v y (u x) ≠ 0)
    (h : Factors (fun x y => R F n x y * v y (u x)) a b) :
    2^(n/384) ≤ 2*r*a*b :=
  exponential_penalty (matrix_spectral_plane _) u v hr hne h

end MatchPrice
#print axioms MatchPrice.weighted_disjointness
#print axioms MatchPrice.Attention.quartic_mean_explicit
#print axioms MatchPrice.arbitrary_completion
#print axioms MatchPrice.Attention.quartic_tables_bound
#print axioms MatchPrice.Attention.quartic_mean_bound
#print axioms MatchPrice.disjointness_bound
#print axioms MatchPrice.disjointness_bound_odd
#print axioms MatchPrice.reads_bound
