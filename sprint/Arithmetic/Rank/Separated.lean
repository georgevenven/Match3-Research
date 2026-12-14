import BMM
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
The exact arithmetic interface for the unpadded Boolean restriction.
The exponent is a premise of the portable statements. The independent
upstream build instantiates it using Rectangle.WeightedRankLE.full.
-/

noncomputable section
namespace Arithmetic.Rank
open Arithmetic.BMM

abbrev Position (t : ℕ) := Fin t × Fin t
abbrev Triple (t : ℕ) (K : Type*) := Position t → Position t → Position t → K

variable {K : Type*} [Field K] {t r s : ℕ}

/-- The matching at a fixed public target z. -/
def Edge (z x y : Position t) : Prop :=
  x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2

instance (z x y : Position t) : Decidable (Edge z x y) := by
  unfold Edge
  infer_instance

/-- A shared list of products. Each term can have a different coefficient at every target. -/
def Sep (T : Triple t K) (r : ℕ) : Prop :=
  ∃ (a b c : Fin r → Position t → K),
    ∀ x y z, ∑ i : Fin r, a i x * b i y * c i z = T x y z

/-- Same summation order, variable domains and index convention as OpenAI's WeightedRankLE. -/
def Weighted (w : Fin t → Fin t → Fin t → K) (r : ℕ) : Prop :=
  ∃ (a : Fin r → Position t → K) (b : Fin r → Position t → K)
      (c : Fin r → Position t → K),
    ∀ x y z, ∑ i : Fin r, a i x * b i y * c i z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then w x.1 y.2 x.2 else 0

def SquareFloor (K : Type*) [Field K] (t : ℕ) : Prop :=
  ∀ (w : Fin t → Fin t → Fin t → K) (r : ℕ),
    (∀ i j k, w i j k ≠ 0) → Weighted w r → t ^ 9 ≤ r ^ 4

theorem edge_weighted {T : Triple t K} (h : Sep T r)
    (hs : ∀ x y z, T x y z ≠ 0 ↔ Edge z x y) :
    ∃ w : Fin t → Fin t → Fin t → K, (∀ i j k, w i j k ≠ 0) ∧ Weighted w r := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨fun i j k => T (i,k) (k,j) (i,j), ?_, a,b,c, ?_⟩
  · intro i j k
    exact (hs _ _ _).mpr ⟨rfl,rfl,rfl⟩
  · rintro ⟨i,k⟩ ⟨l,j⟩ ⟨m,n⟩
    rw [h]
    split
    · next e =>
        obtain ⟨e₁,e₂,e₃⟩ := e
        change i = m at e₁
        change k = l at e₂
        change j = n at e₃
        subst m; subst l; subst n
        rfl
    · next e =>
        by_contra he
        exact e ((hs _ _ _).mp he)

theorem edge_floor (hK : SquareFloor K t) {T : Triple t K} (h : Sep T r)
    (hs : ∀ x y z, T x y z ≠ 0 ↔ Edge z x y) : t ^ 9 ≤ r ^ 4 := by
  obtain ⟨w,hw,hwr⟩ := edge_weighted h hs
  exact hK w r hw hwr

/-- The architecture assumption is confined to the separated representation.
The two individual functions may be arbitrary, even nonlinear. -/
def ZeroRead (t r : ℕ) (K : Type*) [Field K] (strict : Bool) : Prop :=
  ∃ (a b : Fin r → BoolMatrix t → K) (c : Fin r → Position t → K),
    ∀ X Y z, (∑ i : Fin r, a i X * b i Y * c i z) ≠ 0 ↔
      Accept (M t) strict (label t X Y) (.target z)

theorem zeroRead_weighted {strict : Bool} (ht : 2 ≤ t) (h : ZeroRead t r K strict) :
    ∃ w : Fin t → Fin t → Fin t → K, (∀ i j k, w i j k ≠ 0) ∧ Weighted w r := by
  obtain ⟨a,b,c,h⟩ := h
  let T : Triple t K := fun x y z => ∑ i, a i (singleton x) * b i (singleton y) * c i z
  have hp : Sep T r := ⟨fun i x => a i (singleton x), fun i y => b i (singleton y), c,
    fun _ _ _ => rfl⟩
  apply edge_weighted hp
  exact fun x y z => (h (singleton x) (singleton y) z).trans
    (accept_target_singleton_iff ht strict x y z)

theorem zeroRead_floor {strict : Bool} (ht : 2 ≤ t) (hK : SquareFloor K t)
    (h : ZeroRead t r K strict) : t ^ 9 ≤ r ^ 4 := by
  obtain ⟨w,hw,hwr⟩ := zeroRead_weighted ht h
  exact hK w r hw hwr

/-- At most p charged terms per worker forces (3p)^4 ≥ t.
Equivalently N = 3t² ≤ 3^9 p^8. -/
theorem per_worker (ht : 0 < t) (hr : t ^ 9 ≤ r ^ 4) {p : ℕ} (hp : r ≤ N t * p) :
    t ≤ (3 * p)^4 := by
  have h := Nat.le_trans hr (Nat.pow_le_pow_left hp 4)
  have hn : (N t * p)^4 = t^8 * (3 * p)^4 := by
    rw [N, show 3 * t^2 * p = t^2 * (3 * p) by ac_rfl, mul_pow, ← pow_mul]
  rw [hn,show t^9 = t^8*t by rw [← pow_succ]] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos ht)

theorem unpadded_cost {strict : Bool} (ht : 2 ≤ t) (hK : SquareFloor K t)
    (h : ZeroRead t r K strict) {p : ℕ} (hp : r ≤ N t * p) : N t ≤ 3^9 * p^8 := by
  have h' := per_worker (by omega : 0 < t) (zeroRead_floor ht hK h) hp
  calc
    N t = 3 * t^2 := rfl
    _ ≤ 3 * ((3*p)^4)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h' 2)
    _ = 3^9 * p^8 := by rw [←pow_mul, mul_pow, ←mul_assoc]; rfl

#print axioms edge_weighted
#print axioms zeroRead_weighted
#print axioms zeroRead_floor
#print axioms per_worker
#print axioms unpadded_cost

end Arithmetic.Rank
