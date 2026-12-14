import StarClaim
/-!
There are n³ potential witnesses. A worker with b bits of independent
information from each side can cover only O(b²) of them on average.
All operations other than receiving the two messages and the final OR
are unconstrained. There is no assumption of monotonicity or linearity.
-/
noncomputable section
namespace StarMasks.Protocol
open Finset BatchTags ForcedBits
open scoped Classical
variable {n p q : ℕ} {W C D : Type} [Fintype W] [Fintype C] [Fintype D]

theorem union_budget {P : Protocol n W C D} (h : P.Correct)
    (hp : Fintype.card C ≤ 2^p) (hq : Fintype.card D ≤ 2^q) :
    2 * (∑ k : Fin n, ∑ x : Bits n, ∑ s : Mask n, cost k x s) ≤
      Fintype.card W * (Fintype.card (Mask n) * (Fintype.card (Bits n) *
        ((2*p^2+4)+(2*q^2+4)))) := by
  have hu (k : Fin n) (x : Bits n) :
      2 * (∑ s : Mask n, cost k x s) ≤
        ∑ w, ((∑ s, charge (P.left w) x k s) + (∑ s, charge (P.right w) x k s)) := by
    have ht := sum_le_sum (s := univ) (fun s _ => pair h x s k)
    rw [← mul_sum,sum_comm] at ht
    apply ht.trans
    exact le_of_eq (sum_congr rfl (fun w _ => by
      rw [sum_add_distrib]
      exact congrArg (_ + ·) (Equiv.sum_comp (perm k) (charge (P.right w) x k))))
  have hk (k : Fin n) := sum_le_sum (s := univ) (fun x _ => hu k x)
  have hs := sum_le_sum (s := univ) (fun k _ => hk k)
  simp only [← mul_sum] at hs
  apply hs.trans
  have he (k : Fin n) :
      ∑ x : Bits n, ∑ w, ((∑ s, charge (P.left w) x k s) + (∑ s, charge (P.right w) x k s)) =
      ∑ w, ∑ x : Bits n, ((∑ s, charge (P.left w) x k s) + (∑ s, charge (P.right w) x k s)) := sum_comm
  simp only [he]
  rw [sum_comm]
  conv_rhs => rw [← Nat.cast_id (Fintype.card W),← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro w _
  simp only [sum_add_distrib]
  exact (Nat.add_le_add (budget hp (P.left w)) (budget hq (P.right w))).trans
    (le_of_eq (by ring))

theorem lower {P : Protocol n W C D} (h : P.Correct)
    (hp : Fintype.card C ≤ 2^p) (hq : Fintype.card D ≤ 2^q) :
    n^3 ≤ 4 * Fintype.card W * ((2*p^2+4)+(2*q^2+4)) := by
  have ht := sum_le_sum (s := univ) (fun (k : Fin n) _ => total k)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,← mul_sum] at ht
  have hu := Nat.mul_le_mul_left 4 (union_budget h hp hq)
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card (Mask n) * Fintype.card (Bits n))
    _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  exact (le_of_eq (by ring : Fintype.card (Mask n) * Fintype.card (Bits n) * n^3 =
    n * (Fintype.card (Bits n) * Fintype.card (Mask n) * n^2))).trans
    (ht.trans ((le_of_eq (by ring : (8:ℕ) * (∑ k : Fin n, ∑ x : Bits n, ∑ s : Mask n, cost k x s) =
        4 * (2 * (∑ k : Fin n, ∑ x : Bits n, ∑ s : Mask n, cost k x s)))).trans
      (hu.trans (le_of_eq (by ring)))))

theorem square {P : Protocol n W C D} (h : P.Correct) (hn : 0 < n)
    (hw : Fintype.card W ≤ 3*n^2)
    (hp : Fintype.card C ≤ 2^p) (hq : Fintype.card D ≤ 2^p) :
    n ≤ 48*p^2+96 := by
  apply Nat.le_of_mul_le_mul_left (c := n^2) _ (by positivity)
  rw [← pow_succ]
  exact (lower h hp hq).trans
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hw)).trans (le_of_eq (by ring)))

end StarMasks.Protocol
#print axioms StarMasks.Protocol.lower
#print axioms StarMasks.Protocol.square
