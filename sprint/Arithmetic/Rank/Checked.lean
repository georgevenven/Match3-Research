import Upstream
import OAI.LinearAlgebra.MatrixExponent.FieldFormula

/-!
Closed applications to the unpadded Match3 family. There are no
user-provided asymptotic rank or spectral hypotheses in this file.
-/
noncomputable section
namespace Arithmetic.Rank

variable {K : Type*} [Field K] {t r p : ℕ} {strict : Bool}

theorem nine_fourths (K : Type*) [Field K] (ht : 0 < t) : SquareFloor K t :=
  square_of_omega K ht (OAI.LinearAlgebra.MatrixExponent.omega_eq K)

theorem checked_zero (ht : 2 ≤ t) (h : ZeroRead t r K strict) :
    t^9 ≤ r^4 :=
  zeroRead_floor ht (nine_fourths K (by omega)) h

theorem checked_zero_workers (ht : 2 ≤ t) (h : ZeroRead t r K strict)
    (hp : r ≤ Arithmetic.BMM.N t * p) : Arithmetic.BMM.N t ≤ 3^9 * p^8 :=
  unpadded_cost ht (nine_fourths K (by omega)) h hp

theorem checked_partial (ht : 0 < t) {w : Fin t → Fin t → Fin t → K} (hr : Weighted w r) :
    (OAI.LinearAlgebra.MatrixExponent.Rectangle.supportSize w : ℝ) * (t : ℝ) ^ (9/4 : ℝ)
      ≤ (t : ℝ)^3 * r :=
  partial_support ht (OAI.LinearAlgebra.MatrixExponent.omega_eq K) hr

variable [CharZero K] {B : Position t → Form t}

theorem checked_signed (ht : 2 ≤ t) (ans : Answers B strict)
    (d : Position t → ℕ) (ha : ∀ z, Anchors (B z) z (d z)) (h : Sep (mixed K B) r) :
    t ^ 9 ≤ (r + ∑ z, (4 * d z + 7)) ^ 4 :=
  signed_floor ht ans (nine_fourths K (by omega)) d ha h

theorem checked_signed_workers (ht : 2 ≤ t) (ans : Answers B strict)
    (d : ℕ) (ha : ∀ z, Anchors (B z) z d) (h : Sep (mixed K B) r)
    (hp : r ≤ Arithmetic.BMM.N t * p) : t ≤ (3*p + 4*d + 7)^4 :=
  signed_cost ht ans (nine_fourths K (by omega)) d ha h hp

#print axioms OAI.LinearAlgebra.MatrixExponent.omega_eq
#print axioms nine_fourths
#print axioms checked_zero
#print axioms checked_zero_workers
#print axioms checked_partial
#print axioms checked_signed
#print axioms checked_signed_workers
end Arithmetic.Rank
