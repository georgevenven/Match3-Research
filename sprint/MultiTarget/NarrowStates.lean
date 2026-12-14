import Narrow
/-!
The exact score takes at most (L+2)² values. One more operation, rounding
down at scale B²/2, leaves fewer than 8(L+1) values and preserves the decision.
This separates exact alphabet size from the number of values after rounding.
-/
noncomputable section
namespace MultiTarget.Signed.Narrow
open BatchTags Finset
open scoped Classical
variable {n L d : ℕ} {strict : Bool}

def partialHits (X Y : ListOf n L) (z : Edge n) :=
  univ.filter (fun j => near X (Y j) z)

theorem indicator_sum (X : ListOf n L) (y : Option (Edge n)) (z : Edge n) :
    mass X y z = 1 + (B L-1)*(if near X y z then 1 else 0) +
      (B L^2-B L)*(if Wide.accepts X y z then 1 else 0) := by
  have he : Wide.accepts X y z → near X y z := by
    rintro ⟨t,e,h⟩
    exact ⟨t,e,Or.inl h.1⟩
  rw [split_mass]
  split_ifs <;> first | ring1 | tauto

def total (L : ℕ) (p q : ℕ) := (L:ℝ) + 2 + (B L-1)*p + (B L^2-B L)*q

theorem total_eq (X Y : ListOf n L) (z : Edge n) :
    Z X Y z = total L (partialHits X Y z).card (Wide.hits X Y z).card := by
  simp only [Z,total,indicator_sum,sum_add_distrib,← mul_sum,sum_boole,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,partialHits,Wide.hits]
  ring

theorem size (X : ListOf n L) (z : Edge n) : ((table n L).answers X z).card ≤ (L+2)^2 := by
  let out (i : Fin (L+2) × Fin (L+2)) := fun _ : Unit => 1 / total L i.1.val i.2.val
  have h : (table n L).answers X z ⊆ univ.image out := by
    intro w hw
    obtain ⟨Y,rfl⟩ := ((table n L).mem_answers).mp hw
    have h₁ : (partialHits X Y z).card ≤ L+1 := by simpa using card_le_univ (partialHits X Y z)
    have h₂ : (Wide.hits X Y z).card ≤ L+1 := by simpa using card_le_univ (Wide.hits X Y z)
    refine mem_image.mpr ⟨(⟨_,Nat.lt_succ_of_le h₁⟩,⟨_,Nat.lt_succ_of_le h₂⟩),mem_univ _,?_⟩
    funext c
    rw [output,total_eq]
  exact (card_le_card h).trans (card_image_le.trans (by simp [sq]))

def rounded (X Y : ListOf n L) (z : Edge n) :=
  ⌊(B L^2/2) * (table n L).word X Y z ()⌋₊

theorem rounded_correct (hn : 3 ≤ n) (X Y : ListOf n L) (z : Edge n) :
    rounded X Y z = 0 ↔ decision d strict X Y z := by
  rw [rounded,Nat.floor_eq_zero,output,mul_one_div,div_lt_iff₀ (pos _ _ _),one_mul]
  constructor
  · intro h
    by_contra he
    exact (not_lt_of_ge h.le) (no hn he)
  · intro h
    have he := yes hn h
    linarith [sq_nonneg (B L)]

theorem rounded_bound (X Y : ListOf n L) (z : Edge n) :
    rounded X Y z < 8*(L+1) := by
  rw [rounded,output,mul_one_div]
  have hz := pos X Y z
  rw [Nat.floor_lt (by positivity),div_lt_iff₀ hz]
  push_cast
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (minimum X Y z) (by positivity))
  unfold B
  nlinarith [Nat.cast_nonneg (α := ℝ) L]

end MultiTarget.Signed.Narrow
#print axioms MultiTarget.Signed.Narrow.size
#print axioms MultiTarget.Signed.Narrow.rounded_correct
#print axioms MultiTarget.Signed.Narrow.rounded_bound
