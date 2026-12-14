import BadTriples

/-!
Finite simultaneous-error inequality for a three-party diagonal.
The energy is integer-valued after clearing the dyadic denominator.
Both the slice factors and the field of characteristic zero are arbitrary.
-/
noncomputable section
namespace Arithmetic.ModSlice
open Finset
variable {I K : Type*} [DecidableEq I] [Field K] [CharZero K]

/-- The residual in units of one dyadic tick. -/
def ticks (b q : ℕ) (A G : Cube I ℤ) (e : Triple I) : ℤ :=
  (if onSame e then (2 : ℤ)^b else 0) - A e.1 e.2.1 e.2.2 -
    2^(b + q) * G e.1 e.2.1 e.2.2

def energy (U : Finset I) (b q : ℕ) (A G : Cube I ℤ) : ℤ :=
  ∑ e ∈ U ×ˢ U ×ˢ U, ticks b q A G e ^ 2

def diagSet (U : Finset I) (A : Cube I ℤ) (a : ℕ) :=
  (U \ good U A a).image (fun i => (i,i,i))

theorem diagSet_card (U : Finset I) (A : Cube I ℤ) (a : ℕ) :
    (diagSet U A a).card = U.card - (good U A a).card := by
  unfold diagSet
  rw [card_image_of_injective _ (fun i j h => congrArg Prod.fst h),
      card_sdiff_of_subset (show good U A a ⊆ U from filter_subset _ _)]

theorem square_ge_one {z : ℤ} (h : z ≠ 0) : 1 ≤ z^2 := by
  rcases lt_or_gt_of_ne h with hl | hg
  · have : z ≤ -1 := by omega
    nlinarith
  · have : 1 ≤ z := by omega
    nlinarith

theorem diag_cost {U : Finset I} {b q : ℕ} (hq : 1 ≤ q)
    {A G : Cube I ℤ} {e : Triple I} (h : e ∈ diagSet U A (b + q)) :
    (4 : ℤ)^b ≤ ticks b q A G e ^ 2 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨hu,hg⟩ := mem_sdiff.mp hi
  have hd : (2 : ℤ)^(b + q) ∣ A i i i := by
    by_contra hn
    exact hg (mem_filter.mpr ⟨hu,hn⟩)
  obtain ⟨x,hx⟩ := hd
  have hn : (1 : ℤ) - 2^q * (x + G i i i) ≠ 0 := by
    obtain ⟨a,ha⟩ : (2 : ℤ) ∣ (2 : ℤ)^q := dvd_pow_self _ (by omega)
    rw [ha,mul_assoc]
    omega
  have he : ticks b q A G (i,i,i) = 2^b * (1 - 2^q * (x + G i i i)) := by
    simp [ticks,onSame,hx,pow_add]
    ring
  rw [he,mul_pow,← pow_mul,Nat.mul_comm, pow_mul]
  rw [show (2 : ℤ)^2 = 4 by decide]
  have h0 : 0 ≤ (4 : ℤ)^b := by positivity
  exact le_mul_of_one_le_right h0 (square_ge_one hn)

theorem off_cost {U : Finset I} {b q : ℕ} {A G : Cube I ℤ} {e : Triple I}
    (h : e ∈ bad U A (b + q)) : 1 ≤ ticks b q A G e ^ 2 := by
  obtain ⟨-,hn,hd⟩ := mem_filter.mp h
  apply square_ge_one
  intro he
  apply hd
  refine ⟨- G e.1 e.2.1 e.2.2, ?_⟩
  unfold ticks at he
  rw [if_neg hn] at he
  rw [mul_neg]
  omega

theorem energy_lower (U : Finset I) (b q : ℕ) (hq : 1 ≤ q) (A G : Cube I ℤ) :
    (4 : ℤ)^b * (↑U.card - ↑(good U A (b+q)).card) + ↑(bad U A (b+q)).card ≤
      energy U b q A G := by
  let D := diagSet U A (b+q)
  let J := bad U A (b+q)
  have hD : D ⊆ U ×ˢ U ×ˢ U := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have h := (mem_sdiff.mp hi).1
    exact mem_product.mpr ⟨h,mem_product.mpr ⟨h,h⟩⟩
  have hJ : J ⊆ U ×ˢ U ×ˢ U := filter_subset _ _
  have hDJ : Disjoint D J := by
    apply disjoint_left.mpr
    intro e he hj
    obtain ⟨i,-,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hj).2.1 ⟨rfl,rfl⟩
  have hv := card_le_card (show good U A (b+q) ⊆ U from filter_subset _ _)
  calc
    _ = (∑ _e ∈ D, (4 : ℤ)^b) + ∑ _e ∈ J, (1 : ℤ) := by
      simp [D,J,diagSet_card,Nat.cast_sub hv,mul_comm]
    _ ≤ (∑ e ∈ D, ticks b q A G e ^ 2) + ∑ e ∈ J, ticks b q A G e ^ 2 :=
      add_le_add (sum_le_sum fun _ h => diag_cost hq h) (sum_le_sum fun _ h => off_cost h)
    _ = ∑ e ∈ D ∪ J, ticks b q A G e ^ 2 := (sum_union hDJ).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (union_subset hD hJ) (fun _ _ _ => sq_nonneg _)

/-- A finite tradeoff with no hidden constants. The two witnesses are
the number of surviving diagonal entries and the number of off-diagonal
entries carrying a nonzero residue. -/
theorem two_error {U : Finset I} {T : Cube I K} {r b q : ℕ} (hq : 1 ≤ q)
    (A G : Cube I ℤ) (ht : Slices T r)
    (hA : ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, (2 : K)^b * T i j k = (A i j k : K)) :
    ∃ v h : ℕ, v ≤ U.card ∧
      (4 : ℤ)^b * (↑U.card - ↑v) + ↑h ≤ energy U b q A G ∧ v^2 ≤ r * (v + 2*h) :=
  ⟨_,_,card_le_card (filter_subset _ _), energy_lower U b q hq A G, finite_rank (b+q) A ht hA⟩

#print axioms Arithmetic.ModSlice.diag_cost
#print axioms Arithmetic.ModSlice.off_cost
#print axioms Arithmetic.ModSlice.energy_lower
#print axioms Arithmetic.ModSlice.two_error
end Arithmetic.ModSlice
