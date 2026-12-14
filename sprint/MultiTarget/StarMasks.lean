import ForcedBits
import BatchTags
/-!
A hard family for simultaneous Boolean products. The two sides are
allowed disjoint sets of inner indices, except at one selected index k.
Fix a mask and a Boolean array. Revealed bits must pay for all choices
of the shared index inside this one array.
-/
noncomputable section
namespace StarMasks
open Finset BatchTags
open scoped Classical
variable {n : ℕ}

abbrev Mask (n : ℕ) := Fin n → Bool
abbrev Bits (n : ℕ) := Edge n → Bool
def keep (s : Mask n) (x : Bits n) : Bits n := fun u => s u.1 && x u
def other (k : Fin n) (s : Mask n) : Mask n := fun j => if j = k then s j else !s j

def perm (k : Fin n) : Equiv.Perm (Mask n) where
  toFun := other k
  invFun := other k
  left_inv s := by funext j; by_cases h : j = k <;> simp [other,h]
  right_inv s := by funext j; by_cases h : j = k <;> simp [other,h]

def flip (I : Type) : Equiv.Perm (I → Bool) where
  toFun x i := !x i
  invFun x i := !x i
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def meet (x y : Bits n) (z : Edge n) : Prop :=
  ∃ l : Fin n, x (l,z.2) = true ∧ y (l,z.1) = true

theorem meet_at (s : Mask n) (x y : Bits n) (z : Edge n) (k : Fin n) :
    meet (keep s x) (keep (other k s) y) z ↔
      s k = true ∧ x (k,z.2) = true ∧ y (k,z.1) = true := by
  constructor
  · rintro ⟨l,hx,hy⟩
    simp only [keep,Bool.and_eq_true] at hx hy
    by_cases h : l = k
    · subst l; exact ⟨hx.1,hx.2,hy.2⟩
    · simp [other,h,hx.1] at hy
  · rintro ⟨hs,hx,hy⟩
    exact ⟨k,by simp [keep,hs,hx],by simp [keep,other,hy,hs]⟩

def part (E : Finset (Edge n)) (k : Fin n) := univ.filter (fun i => (k,i) ∈ E)
def ones (x : Bits n) (k : Fin n) := univ.filter (fun i => x (k,i) = true)
def cost (k : Fin n) (x : Bits n) (s : Mask n) :=
  if s k then (ones x k).card ^ 2 else 0

theorem split (E : Finset (Edge n)) : ∑ k, (part E k).card = E.card := by
  conv_rhs => rw [card_eq_sum_card_fiberwise (s := E) (t := univ) (f := Prod.fst)
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro k _
  refine card_bij (fun i _ => (k,i)) ?_ ?_ ?_
  · exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).2,rfl⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).2
  · rintro ⟨a,b⟩ h
    obtain ⟨hh,rfl⟩ := mem_filter.mp h
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩

theorem slices (E : Finset (Edge n)) : ∑ k, (part E k).card ^ 2 ≤ E.card ^ 2 := by
  calc
    _ ≤ ∑ k, (part E k).card * E.card := by
      apply sum_le_sum
      intro k _
      rw [sq]
      apply Nat.mul_le_mul_left
      exact (single_le_sum (s := univ) (f := fun j => (part E j).card)
        (fun _ _ => Nat.zero_le _) (mem_univ k)).trans (split E).le
    _ = _ := by rw [← sum_mul,split,sq]

theorem amgm (a b : ℕ) : 2*(a*b) ≤ a^2+b^2 := by
  rcases le_total a b with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (Nat.le_add_right _ (t^2)).trans (le_of_eq (by ring))
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (Nat.le_add_right _ (t^2)).trans (le_of_eq (by ring))

theorem two_sides (k : Fin n) (x : Bits n) :
    n^2 ≤ 2*((ones x k).card^2+(ones (flip _ x) k).card^2) := by
  have h : (ones x k).card + (ones (flip _ x) k).card = n := by
    simpa [ones,flip] using card_filter_add_card_filter_not (s := univ) (fun i => x (k,i) = true)
  have hs (a b : ℕ) : (a+b)^2 ≤ 2*(a^2+b^2) := by linarith only [amgm a b]
  exact (congrArg (fun t => t^2) h.symm).le.trans (hs _ _)

theorem total (k : Fin n) :
    Fintype.card (Bits n) * Fintype.card (Mask n) * n^2 ≤
      8 * (∑ x : Bits n, ∑ s : Mask n, cost k x s) := by
  have h (x : Bits n) : Fintype.card (Mask n) * (ones x k).card^2 =
      2 * ∑ s : Mask n, cost k x s := by
    have he (s : Mask n) : (ones x k).card^2 = cost k x s + cost k x (flip _ s) := by
      cases h' : s k <;> simp [flip,cost,h']
    have hh := sum_congr (s₁ := univ) rfl (fun s _ => he s)
    rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,
      Equiv.sum_comp (flip _) (cost k x)] at hh
    rw [two_mul]; exact hh
  have ht := sum_le_sum (s := univ) (fun x _ => two_sides k x)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← mul_sum,sum_add_distrib,
    Equiv.sum_comp (flip _) (fun x => (ones x k).card^2)] at ht
  have hsum := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  rw [← mul_sum,← mul_sum] at hsum
  have hu := Nat.mul_le_mul_left (Fintype.card (Mask n)) ht
  rw [mul_left_comm (Fintype.card (Mask n)) 2, mul_add (Fintype.card (Mask n)),hsum] at hu
  rw [mul_comm (Fintype.card (Bits n)),mul_assoc]
  exact hu.trans (le_of_eq (by ring))

end StarMasks
#print axioms StarMasks.meet_at
#print axioms StarMasks.slices
#print axioms StarMasks.total
