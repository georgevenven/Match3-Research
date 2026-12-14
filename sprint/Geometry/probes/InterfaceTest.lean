import Records
import Ternary

/- Independent integration test. Does not assume an arbitrary second layer
   has a low-arity representation. The readout hypothesis is explicit. -/
noncomputable section
namespace GeometryAudit
open MatchPrice Finset
open OAI.LinearAlgebra.FiniteFourier
open scoped Classical
abbrev Bits (n : ℕ) := Fin n → Bool
variable {F J S I L : Type} [Field F] [Fintype J] [Fintype S] [Fintype I]
  [LinearOrder L] {U : Finset L} {n k : ℕ}

def budget (J S I : Type) [Fintype J] [Fintype S] [Fintype I] (U : Finset L) (n : ℕ) :=
  Fintype.card J * Fintype.card S * (#U * (2*(n+1))) ^ Fintype.card I

theorem read_to_fourier
    (A : J → RowRead (Bits n) (Bits n) S I L U)
    (ht : Tables (fun j => (A j).record) k
      (fun x y => bit F (compatible safe x y)))
    (hb : 0 < budget J S I U n)
    (hg : Admissible (GroupN 2 n) F)
    (P : Price F (Character (GroupN 2 n) F) (GroupN 2 n)) :
    let a := (budget J S I U n)^k
    P.val (fun χ x => fourierMatrix (GroupN 2 n) F χ x) ^ 3 ≤
      4 * ((2:ℝ)^n)^3 * ((a:ℝ)*a)^2 := by
  have hX : Fintype.card (Bits n) ≤ 2^n := by simp [Bits]
  exact (binary F).price_bound (pow_pos hb k) hg (read_cost A hX ht) P

/-- A test for a logically insufficient hypothesis. The abstract Price
   interface alone admits the all-zero function. -/
def zeroPrice (F X Y : Type) [Field F] [Fintype X] [Fintype Y] : Price F X Y where
  val _ := 0
  nonneg _ := le_rfl
  zero := rfl
  add _ _ := by simp
  atom _ _ := by simp; positivity

end GeometryAudit

#print axioms MatchPrice.Read.cell
#print axioms MatchPrice.RowRead.cell
#print axioms MatchPrice.read_cost
#print axioms MatchPrice.erase_weight
#print axioms MatchPrice.clear_divisor
#print axioms MatchPrice.Price.stars
#print axioms MatchPrice.Price.sandwich
#print axioms MatchPrice.Gadget.price_bound
#print axioms MatchPrice.compress3
#print axioms MatchPrice.ternary
#print axioms MatchPrice.Factors.baseChange
#print axioms GeometryAudit.read_to_fourier
#print axioms GeometryAudit.zeroPrice
