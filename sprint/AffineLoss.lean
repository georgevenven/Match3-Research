import AffineMasks
import BucketBound

/-!
For a set of c occupied buckets and an interval of m residues,
the number of affine draws missing the set is at most p² ceil(p/c)/m.
All inequalities are in the naturals.
-/
noncomputable section
namespace AffineLoss
open Finset AffineMasks BucketBound
variable {p : ℕ} [Fact p.Prime]

def count (B T : Finset (ZMod p)) (u : Draw p) := ∑ y ∈ T, hit B y u
def miss (B T : Finset (ZMod p)) (u : Draw p) : ℕ := if count B T u = 0 then 1 else 0

lemma mean (B T : Finset (ZMod p)) :
    ∑ u, count B T u = p*(#B*#T) := by
  unfold count
  rw [sum_comm]
  simp only [mass,sum_const,smul_eq_mul]
  ring

lemma second (B T : Finset (ZMod p)) :
    ∑ u, count B T u ^ 2 ≤ p*(#B*#T)+(#B*#T)^2 := by
  have pair_bound (z y : ZMod p) :
      ∑ u, hit B z u * hit B y u ≤ (if z = y then p*#B else 0) + #B^2 := by
    by_cases h : z = y
    · subst y
      have same (u : Draw p) : hit B z u * hit B z u = hit B z u := by
        unfold hit; split <;> decide
      simp [same,mass]
    rw [if_neg h,zero_add,joint B h]
  unfold count
  simp_rw [sq (∑ _ ∈ T, _),sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ z ∈ T, ∑ y ∈ T, ((if z = y then p*#B else 0) + #B^2) := by
      apply sum_le_sum
      intro z _
      rw [sum_comm]
      exact sum_le_sum (fun y _ => pair_bound z y)
    _ = ∑ _z ∈ T, (p*#B+#T*#B^2) := by
      refine sum_congr rfl ?_
      intro z hz
      simp [sum_add_distrib,hz]
    _ = _ := by simp only [sum_const,smul_eq_mul]; ring

private lemma dev (n t x : ℕ) :
    t^2*(if x=0 then (1:ℕ) else 0)+(2*n*t)*x ≤ n^2*x^2+t^2 := by
  by_cases h : x=0
  · simp [h]
  rw [if_neg h,mul_zero,zero_add]
  nlinarith [sq_nonneg ((n:ℤ)*x-t)]

theorem loss {B T : Finset (ZMod p)} (hb : 0 < #B) (ht : T.Nonempty) :
    #B * ∑ u, miss B T u ≤ p^2 * rate p #T := by
  have hc : 0 < #T := card_pos.mpr ht
  let t := #B * #T
  have tp : 0 < t := Nat.mul_pos hb hc
  have a : t^2*(∑ u, miss B T u)+(2*p*t)*(∑ u, count B T u) ≤
       p^2*(∑ u, count B T u ^ 2)+p^2*t^2 := by
    simpa only [miss, sum_add_distrib,← mul_sum,sum_const,card_univ,size,smul_eq_mul]
      using sum_le_sum (s:=univ) (fun u _ => dev p t (count B T u))
  rw [mean] at a
  have a' : t^2*(∑ u, miss B T u)+(2*p*t)*(p*t) ≤ p^2*(p*t+t^2)+p^2*t^2 :=
    a.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (second B T)) _)
  have b : t * ∑ u, miss B T u ≤ p^2*p := by
    apply Nat.le_of_mul_le_mul_left _ tp
    apply Nat.le_of_add_le_add_right (b:=(2*p*t)*(p*t))
    rw [← mul_assoc,← sq]
    exact a'.trans (le_of_eq (by ring))
  apply Nat.le_of_mul_le_mul_right _ hc
  calc
    _ = t * ∑ u, miss B T u := by unfold t; ring
    _ ≤ p^2*p := b
    _ ≤ _ := by rw [mul_assoc (p^2)]; exact Nat.mul_le_mul_left _ (bounds hc).1

end AffineLoss
