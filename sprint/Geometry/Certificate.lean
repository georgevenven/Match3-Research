import Spectrum
import Records

/-!
# An exact lower bound from planar prices

The lower bound uses a single tested output of the network.
It is conditional only on the displayed geometry object, which is
specialized in the all-field file. All fields below are in universe zero.
-/
noncomputable section
namespace MatchPrice
open Finset
open OAI.LinearAlgebra.FiniteFourier
open scoped Classical

abbrev Bits (n : ℕ) := Fin n → Bool

variable {F : Type} [Field F] {n a b k r : ℕ}

/-- Disjointness in the convention that one means no intersection. -/
def R (F : Type) [Field F] (n : ℕ) : Bits n → Bits n → F :=
  fun x y => bit F (compatible safe x y)

lemma pos_left {X Y : Type} {M : X → Y → F} (h : Factors M a b)
    {x : X} {y : Y} (he : M x y ≠ 0) : 0 < a := by
  obtain ⟨I,fI,u,v,hu,hv,e⟩ := h
  rw [e] at he
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero he
  exact lt_of_lt_of_le (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,
    fun hz => hi (by simp [hz])⟩⟩) (hu x)

lemma R_left (h : Factors (R F n) a b) : 0 < a := by
  have hh : R F n (fun _ => false) (fun _ => false) = 1 :=
    bit_true _ (fun _ => Or.inl rfl)
  exact pos_left h (x := fun _ => false) (y := fun _ => false) (by rw [hh]; exact one_ne_zero)

theorem odd_bound (A : PlaneData F) (hp : (2:F) ≠ 0)
    (h : Factors (R F n) a b) :
    ((2:ℝ)^n) ^ (Real.sqrt 5 - 2) ≤ 4 * ((a:ℝ)*b)^2 := by
  have h2 : ((2:ℕ) : F) ≠ 0 := by simpa using hp
  have hr : IsPrimitiveRoot (-1:F) 2 := by
    refine IsPrimitiveRoot.mk_of_lt _ (by decide) (by ring) ?_
    intro l hl h2l e
    rw [show l = 1 by omega,pow_one] at e
    exact hp (by linear_combination -e)
  exact (binary F).degree A (R_left h) (admissibleN n Nat.prime_two h2 hr) h

/-- In characteristic two each trit uses two of the available coordinates. -/
lemma trit_slice (h : Factors (R F n) a b) :
    Factors (fun x y : Fin (n/2) → Fin 3 => bit F (compatible safe3 x y)) a b := by
  let Z := (Fin (n/2) × Fin 2) ⊕ Fin (n%2)
  have he : Fintype.card (Fin n) = Fintype.card Z := by
    simp only [Z,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  let e : Fin n ≃ Z := Fintype.equivOfCardEq he
  let g (x : Fin (n/2) → Fin 2 → Bool) (v : Z) :=
    Sum.elim (fun i => x i.1 i.2) (fun _ => false) v
  have hh (x y : Fin (n/2) → Fin 2 → Bool) :
      compatible safe (g x ∘ e) (g y ∘ e) ↔ compatible (compatible safe) x y := by
    constructor
    · intro ha i j
      have hi := ha (e.symm (.inl (i,j)))
      simpa [g] using hi
    · intro ha i
      simp only [Function.comp_apply]
      cases e i with
      | inl q => exact ha q.1 q.2
      | inr v => exact Or.inl rfl
  apply compress3
  simpa only [R,hh] using h.relabel (fun x => g x ∘ e) (fun y => g y ∘ e)

theorem degree_bound (A : PlaneData (AlgebraicClosure F))
    (h : Factors (R F n) a b) :
    ((3:ℝ)^(n/2)) ^ (Real.sqrt 5 - 2) ≤ 4 * ((a:ℝ)*b)^2 := by
  let L := AlgebraicClosure F
  have h' : Factors (R L n) a b :=
    Factors.baseChange (E := fun x y : Bits n => compatible safe x y)
      h (algebraMap F L)
  by_cases hc : (2:L) = 0
  · have hp : ((3:ℕ):L) ≠ 0 := by
      push_cast
      intro e
      have hh : (1:L) = 0 := by linear_combination e - hc
      exact one_ne_zero hh
    let : NeZero ((3:ℕ):L) := ⟨hp⟩
    obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L 3
    exact (ternary hζ hc).degree A (R_left h)
      (admissibleN (n/2) Nat.prime_three hp hζ) (trit_slice h')
  · refine le_trans ?_ (odd_bound A hc h')
    apply Real.rpow_le_rpow (by positivity) _ (by
      have := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
      have := Real.sqrt_nonneg 5
      nlinarith)
    calc
      (3:ℝ)^(n/2) ≤ ((2:ℝ)^2)^(n/2) := by gcongr; norm_num
      _ = (2:ℝ)^(2*(n/2)) := (pow_mul _ _ _).symm
      _ ≤ (2:ℝ)^n := by gcongr <;> norm_num; omega

variable {J S I L : Type} [Fintype J] [Fintype S] [Fintype I]
  [LinearOrder L] {U : Finset L}

/-- Bound for a rounded first layer with an arbitrary k-record table expansion.
Only the finite alphabet on actually attained reads is used. -/
theorem table_bound (A : PlaneData (AlgebraicClosure F))
    (T : J → RowRead (Bits n) (Bits n) S I L U)
    (h : Tables (fun j => (T j).record) k (R F n)) :
    let B := Fintype.card J * Fintype.card S * (#U * (2*(n+1))) ^ Fintype.card I
    ((3:ℝ)^(n/2)) ^ (Real.sqrt 5 - 2) ≤ 4 * ((↑(B^k):ℝ) * ↑(B^k))^2 :=
  degree_bound A (read_cost T (by simp [Bits]) h)

/-- The forward direction of clearing a scalar normalization. -/
theorem divisor_bound (A : PlaneData (AlgebraicClosure F))
    (T : J → RowRead (Bits n) (Bits n) S I L U)
    (M : Bits n → Bits n → F) (h : Tables (fun j => (T j).record) k M)
    (u v : Fin r → Bits n → F)
    (e : ∀ x y, R F n x y = (∑ i, u i x * v i y) * M x y) :
    let B := Fintype.card J * Fintype.card S * (#U * (2*(n+1))) ^ Fintype.card I
    ((3:ℝ)^(n/2)) ^ (Real.sqrt 5 - 2) ≤ 4 * ((↑(r*B^k):ℝ) * ↑(r*B^k))^2 :=
  degree_bound A (clear_divisor (read_cost T (by simp [Bits]) h) u v e)

/-- A rank-r completion of the weight only on the disjoint inputs suffices
in the other direction. No nonzero values are prescribed on intersecting inputs. -/
theorem weighted_bound (A : PlaneData (AlgebraicClosure F))
    (T : J → RowRead (Fin r → Bits n) (Fin r → Bits n) S I L U)
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (u : (Fin r → Bits n) → V) (v : (Fin r → Bits n) → V →ₗ[F] F)
    (hr : Module.finrank F (Submodule.span F (Set.range u)) ≤ r)
    (hne : ∀ x y, compatible (compatible safe) x y → v y (u x) ≠ 0)
    (h : Tables (fun j => (T j).record) k
      (fun x y => bit F (compatible (compatible safe) x y) * v y (u x))) :
    let B := Fintype.card J * Fintype.card S * (#U * (2*(n*r+1))) ^ Fintype.card I
    ((3:ℝ)^(n/2)) ^ (Real.sqrt 5 - 2) ≤ 4 * ((↑(r*B^k):ℝ) * ↑(B^k))^2 := by
  have hx : Fintype.card (Fin r → Bits n) ≤ 2^(n*r) := by
    simp [Bits,pow_mul]
  exact degree_bound A (erase_weight (compatible safe) (fun _ => false) (fun _ => false)
    (fun _ _ => Or.inl rfl) (fun _ _ => Or.inr rfl) u v hr hne (read_cost T hx h))

end MatchPrice
