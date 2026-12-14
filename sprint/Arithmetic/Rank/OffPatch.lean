import Separated
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma

/-! Patch an arbitrary tensor from its values outside a union of
target-dependent rows and columns. Pay once per exceptional line. -/
noncomputable section
namespace Arithmetic.Rank

variable {K : Type*} [Field K] {t r s : ℕ}

theorem sep_of_finite {ι : Type} [Fintype ι] (T : Triple t K)
    (a b c : ι → Position t → K)
    (h : ∀ x y z, ∑ i, a i x * b i y * c i z = T x y z) :
    Sep T (Fintype.card ι) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨a ∘ e,b ∘ e,c ∘ e,?_⟩
  intro x y z
  exact (Equiv.sum_comp e (fun i => a i x * b i y * c i z)).trans (h x y z)

theorem Sep.add {T U : Triple t K} (h : Sep T r) (g : Sep U s) : Sep (T + U) (r+s) := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨i,j,k,g⟩ := g
  have hg : Sep (T + U) (Fintype.card (Fin r ⊕ Fin s)) := by
    refine sep_of_finite _ (Sum.elim a i) (Sum.elim b j) (Sum.elim c k) ?_
    intro x y z
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (h x y z) (g x y z)
  simpa only [Fintype.card_sum, Fintype.card_fin] using hg

theorem Sep.swap {T : Triple t K} (h : Sep T r) : Sep (fun x y z => T y x z) r := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨b,a,c,?_⟩
  intro x y z
  simp only [←h,mul_comm (b _ _) (a _ _)]

def charge (B : Position t → Finset (Position t)) : ℕ := ∑ z, (B z).card

theorem sep_rows (T : Triple t K) (B : Position t → Finset (Position t))
    (h : ∀ x y z, x ∉ B z → T x y z = 0) :
    Sep T (charge B) := by
  let I := Σ z : Position t, {x : Position t // x ∈ B z}
  have hI : Fintype.card I = charge B := by
    simp [I,charge]
  rw [← hI]
  refine sep_of_finite (ι := I) _
    (fun i x => if i.2.val = x then 1 else 0)
    (fun i y => T i.2.val y i.1)
    (fun i z => if i.1 = z then 1 else 0) ?_
  intro x y z
  simp only [I, Fintype.sum_sigma, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq',Finset.mem_univ, if_true]
  by_cases hx : x ∈ B z
  · let i : {u // u ∈ B z} := ⟨x,hx⟩
    rw [Fintype.sum_eq_single i]
    · simp [i]
    · intro j hj
      have hne : j.val ≠ x := fun e => hj (Subtype.ext e)
      simp [hne]
  · rw [h x y z hx]
    apply Finset.sum_eq_zero
    intro i _
    have hne : i.val ≠ x := by
      intro e
      exact hx (e ▸ i.property)
    simp [hne]

theorem sep_cols (T : Triple t K) (B : Position t → Finset (Position t))
    (h : ∀ x y z, y ∉ B z → T x y z = 0) :
    Sep T (charge B) :=
  (sep_rows (fun x y z => T y x z) B (fun x y z => h y x z)).swap

theorem Sep.patch {T U : Triple t K} (h : Sep T r)
    (B C : Position t → Finset (Position t))
    (he : ∀ x y z, x ∉ B z → y ∉ C z → U x y z = T x y z) :
    Sep U (r + charge B + charge C) := by
  let P : Triple t K := fun x y z => if x ∈ B z then U x y z - T x y z else 0
  let Q : Triple t K := fun x y z => if x ∈ B z then 0 else U x y z - T x y z
  have hp : Sep P (charge B) := sep_rows _ _ (by
    intro x y z hx
    simp [P,hx])
  have hq : Sep Q (charge C) := sep_cols _ _ (by
    intro x y z hy
    by_cases hx : x ∈ B z
    · simp [Q,hx]
    · simp [Q,hx,he x y z hx hy])
  have e : T + P + Q = U := by
    funext x y z
    by_cases hx : x ∈ B z <;> simp [P,Q,hx]
  rw [←e]
  exact (h.add hp).add hq

#print axioms sep_rows
#print axioms Sep.patch

end Arithmetic.Rank
