import QueryBits

/-! Communication with an arbitrary decoder on the tagged input family. -/
noncomputable section
namespace MultiTarget.Signed
open BatchTags Finset
open scoped Classical
variable {n L d p r : ℕ} {strict : Bool} {Q R : Type}

theorem QueryBits.bits [Fintype Q] (hn : 3 ≤ n) (hL : n ≤ L+1) (z : Edge n)
    (q : ListOf n L → Q) (reply : ListOf n L → ListOf n L → R)
    (decode : ListOf n L → R → Prop)
    (access : ∀ X X', q X = q X' → ∀ Y, reply X Y = reply X' Y)
    (answer : ∀ X Y, decode X (reply X Y) ↔ decision d strict X Y z)
    (budget : Fintype.card Q ≤ 2^p)
    (bound : ∀ X, ∃ V : Finset R, V.card ≤ 2^r ∧ ∀ Y, reply X Y ∈ V) :
    n ≤ p+r := by
  have h : (2:ℕ)^n ≤ 2^(p+r) := by
    rw [pow_add]
    exact (lower hn hL z q reply decode access answer bound).trans
      (Nat.mul_le_mul_right _ budget)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

namespace Narrow
def mask (z : Edge n) (X : ListOf n L) : QueryBits.Mask n := fun k => decide (row X z k)

theorem mask_card (n : ℕ) : Fintype.card (QueryBits.Mask n) = 2^n := by
  simp [QueryBits.Mask]

theorem access (z : Edge n) (X X' : ListOf n L) (e : mask z X = mask z X') (Y : ListOf n L) :
    rounded X Y z = rounded X' Y z := by
  have he (k : Fin n) : row X z k ↔ row X' z k := by
    simpa [mask] using congrFun e k
  have eq : (table n L).query () X z = (table n L).query () X' z := by
    funext k
    rcases k with k|j <;> simp [table,he]
  simp only [rounded,output,Z,mass,Memory.amount,Memory.logit,eq]

theorem attainable (hn : 3 ≤ n) (z : Edge n) :
    ∃ (q : ListOf n L → QueryBits.Mask n)
      (reply : ListOf n L → ListOf n L → ℕ),
      (∀ X X', q X = q X' → ∀ Y, reply X Y = reply X' Y) ∧
      (∀ X Y, reply X Y = 0 ↔ decision d strict X Y z) ∧
      (∀ X Y, reply X Y < 8*(L+1)) :=
  ⟨mask z,fun X Y => rounded X Y z,access z,
    fun X Y => rounded_correct hn X Y z,fun X Y => rounded_bound X Y z⟩

end Narrow
end MultiTarget.Signed
#print axioms MultiTarget.Signed.QueryBits.bits
#print axioms MultiTarget.Signed.Narrow.mask_card
#print axioms MultiTarget.Signed.Narrow.attainable
