import CubePacking
import Dyadic

/-!
Convert sparse coefficient errors to the clean modular slice-rank certificate.
-/
noncomputable section
namespace Arithmetic.ModSlice
open Finset Arithmetic.CubePacking

variable {I K : Type*} [DecidableEq I] [Field K] [CharZero K]

abbrev Triple (I : Type*) := I × I × I

def onSame (e : Triple I) : Prop := e.1 = e.2.1 ∧ e.2.1 = e.2.2

instance (e : Triple I) : Decidable (onSame e) := by
  unfold onSame
  infer_instance

/-- Each forbidden triple supplies a single pair of unequal coordinates. -/
def edge (e : Triple I) : I × I :=
  if e.1 = e.2.1 then (e.1,e.2.2) else (e.1,e.2.1)

theorem clear_edges {S : Finset I} {J : Finset (Triple I)}
    (h : ∀ i ∈ S, ∀ j ∈ S, near (J.image edge) i j → i = j)
    {i j k : I} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hn : ¬ (i=j ∧ j=k)) :
    (i,j,k) ∉ J := by
  intro hm
  have he := mem_image_of_mem edge hm
  by_cases h' : i=j
  · have he' : (i,k) ∈ J.image edge := by simpa [edge,h'] using he
    exact hn ⟨h',h'.symm.trans (h i hi k hk (.inr (.inl he')))⟩
  · have he' : (i,j) ∈ J.image edge := by simpa [edge,h'] using he
    exact h' (h i hi j hj (.inr (.inl he')))

/-- If h off-diagonal entries have a nonzero residue and v diagonal
entries have a nonzero residue then v^2 ≤ r (v + 2 h). -/
theorem corrupted_lower {S : Finset I} {T : Cube I K} {r q b : ℕ}
    (A : Cube I ℤ) (J : Finset (Triple I)) (ht : Slices T r)
    (hA : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, (2 : K)^b * T i j k = (A i j k : K))
    (hd : ∀ i ∈ S, ¬ (2 : ℤ)^q ∣ A i i i)
    (ho : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ¬ (i = j ∧ j = k) →
      (i,j,k) ∉ J → (2 : ℤ)^q ∣ A i j k) :
    S.card^2 ≤ r * (S.card + 2*J.card) := by
  obtain ⟨B,hb,hi,hp⟩ := packing (J.image edge) S
  have hl : B.card ≤ r := by
    refine clean_lower (q := q) (b := b) A ht ?_ (fun i h => hd i (hb h)) ?_
    · exact fun i h j g k l => hA i (hb h) j (hb g) k (hb l)
    · exact fun i h j g k l hn => ho i (hb h) j (hb g) k (hb l) hn (clear_edges hi h g l hn)
  exact hp.trans (Nat.mul_le_mul hl ((weight_le _ _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ card_image_le) _)))

def good (U : Finset I) (A : Cube I ℤ) (q : ℕ) :=
  U.filter (fun i => ¬ (2 : ℤ)^q ∣ A i i i)

def bad (U : Finset I) (A : Cube I ℤ) (q : ℕ) :=
  (U ×ˢ U ×ˢ U).filter (fun e => ¬onSame e ∧ ¬ (2 : ℤ)^q ∣ A e.1 e.2.1 e.2.2)

theorem finite_rank {U : Finset I} {T : Cube I K} {r b : ℕ} (q : ℕ)
    (A : Cube I ℤ) (ht : Slices T r)
    (hA : ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, (2 : K)^b * T i j k = (A i j k : K)) :
    (good U A q).card^2 ≤ r * ((good U A q).card + 2*(bad U A q).card) := by
  have hs : good U A q ⊆ U := filter_subset _ _
  refine corrupted_lower (q := q) (b := b) A _ ht
    (fun i hi j hj k hk => hA i (hs hi) j (hs hj) k (hs hk))
    (fun _ hi => (mem_filter.mp hi).2) ?_
  intro i hi j hj k hk hn he
  by_contra h
  exact he (mem_filter.mpr ⟨mem_product.mpr ⟨hs hi,mem_product.mpr ⟨hs hj,hs hk⟩⟩,hn,h⟩)

#print axioms Arithmetic.ModSlice.clear_edges
#print axioms Arithmetic.ModSlice.corrupted_lower
#print axioms Arithmetic.ModSlice.finite_rank
end Arithmetic.ModSlice
