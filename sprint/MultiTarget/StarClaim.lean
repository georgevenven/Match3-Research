import StarMasks
/-! Binary matrix product via shared, independent summaries of each input.
A target accepts when at least one worker makes a claim. The test at each
worker can be any Boolean function of its two summaries and the target.
-/
noncomputable section
namespace StarMasks
open Finset BatchTags ForcedBits
open scoped Classical
variable {n : ℕ} {W C D : Type}

structure Protocol (n : ℕ) (W C D : Type) where
  left : W → Bits n → C
  right : W → Bits n → D
  claim : W → Edge n → C → D → Prop

namespace Protocol
def Correct (P : Protocol n W C D) :=
  ∀ x y z, (∃ w, P.claim w z (P.left w x) (P.right w y)) ↔ meet x y z

def marked (f : Bits n → C) (s : Mask n) (x : Bits n) := reveal (fun a => f (keep s a)) x

theorem forced {P : Protocol n W C D} (h : P.Correct)
    (x : Bits n) (s : Mask n) (k : Fin n) {i j : Fin n}
    (hs : s k = true) (hi : i ∈ ones x k) (hj : j ∈ ones x k) :
    ∃ w, (k,i) ∈ marked (P.left w) s x ∧ (k,j) ∈ marked (P.right w) (other k s) x := by
  let l := keep s
  let r := keep (other k s)
  have he := (meet_at s x x (j,i) k).mpr ⟨hs,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩
  obtain ⟨w,hw⟩ := (h (l x) (r x) (j,i)).mpr he
  refine ⟨w, (iff_reveal _ _ _).mpr ?_,(iff_reveal _ _ _).mpr ?_⟩
  · intro a ha
    change P.left w (l a) = P.left w (l x) at ha
    have hz := (h (l a) (r x) (j,i)).mp ⟨w,by rw [ha]; exact hw⟩
    exact ((meet_at s a x (j,i) k).mp hz).2.1
  · intro a ha
    change P.right w (r a) = P.right w (r x) at ha
    have hz := (h (l x) (r a) (j,i)).mp ⟨w,by rw [ha]; exact hw⟩
    exact ((meet_at s x a (j,i) k).mp hz).2.2

def charge (f : Bits n → C) (x : Bits n) (k : Fin n) (s : Mask n) :=
  (part (marked f s x) k).card ^ 2

variable [Fintype W]
theorem pair {P : Protocol n W C D} (h : P.Correct)
    (x : Bits n) (s : Mask n) (k : Fin n) :
    2 * cost k x s ≤ ∑ w, (charge (P.left w) x k s +
        charge (P.right w) x k (other k s)) := by
  unfold cost
  split
  next hs =>
    let A := fun w => part (marked (P.left w) s x) k
    let B := fun w => part (marked (P.right w) (other k s) x) k
    have he : (ones x k) ×ˢ (ones x k) ⊆ univ.biUnion (fun w => A w ×ˢ B w) := by
      rintro ⟨i,j⟩ hij
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      obtain ⟨w,ha,hb⟩ := forced h x s k hs hi hj
      exact mem_biUnion.mpr ⟨w,mem_univ _,mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,mem_filter.mpr ⟨mem_univ _,hb⟩⟩⟩
    rw [sq,← card_product]
    apply le_trans (Nat.mul_le_mul_left 2 ((card_le_card he).trans card_biUnion_le))
    rw [mul_sum]
    exact sum_le_sum fun w _ => by rw [card_product]; exact amgm _ _
  next => simp

theorem budget [Fintype C] {p : ℕ} (hc : Fintype.card C ≤ 2^p) (f : Bits n → C) :
    ∑ k, ∑ x, ∑ s, charge f x k s ≤
      Fintype.card (Mask n) * (Fintype.card (Bits n) * (2*p^2+4)) := by
  have hh (s : Mask n) : ∑ x, ∑ k, charge f x k s ≤
      Fintype.card (Bits n) * (2*p^2+4) :=
    (sum_le_sum (s := univ) fun x _ => slices (marked f s x)).trans
      (second (I := Edge n) (fun a => f (keep s a)) hc)
  have ht := sum_le_sum (s := univ) (fun s _ => hh s)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,sum_comm] at ht
  rw [sum_comm]
  exact le_trans (le_of_eq (sum_congr rfl fun x _ => sum_comm)) ht

end Protocol
end StarMasks
#print axioms StarMasks.Protocol.forced
#print axioms StarMasks.Protocol.pair
#print axioms StarMasks.Protocol.budget
