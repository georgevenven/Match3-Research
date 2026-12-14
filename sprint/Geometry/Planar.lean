import Certificate
import OAI.LinearAlgebra.FiniteFourier.RadialPlaneLaws
import OAI.LinearAlgebra.FiniteFourier.RectangleWidth

/-! The geometric input needed here is only the two-dimensional instance. -/
noncomputable section
namespace MatchPrice
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
variable {F : Type} [Field F]

def PlaneData.ofConvex (P : SpectralPlacementPrices F Plane)
    (hc : ∀ {I : Type} [Fintype I] (T : Raw.{0} I F), ConvexOn ℝ Set.univ (P.price T)) :
    PlaneData F where
  P := tangentPlane P
  laws := tangentPlane_fourierPlaneLaws P hc
  normal := by
    rw [rectangle_diagonal_price (L := 2*1) (W := 2*2) _ (tangentPlane_fourierPlaneLaws P hc).flat
      (by norm_num) (by norm_num)]
    norm_num

def PlaneExists (F : Type) [Field F] : Prop :=
  ∃ P : SpectralPlacementPrices F Plane,
    ∀ {I : Type} [Fintype I] (T : Raw.{0} I F), ConvexOn ℝ Set.univ (P.price T)

def PlaneData.ofExists (h : PlaneExists F) : PlaneData F :=
  .ofConvex (Classical.choose h) (Classical.choose_spec h)

end MatchPrice
