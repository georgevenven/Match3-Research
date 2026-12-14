import Promise
import Words
import Floors

/-!
An exponential obstruction to turning an architecture and its promise correctness
into small linear restrictions.  All words, outputs and messages in the first
statement refer to the actual position-free matrix model.  In the second we
allow arbitrary functions on either side of the cut.
-/
noncomputable section
namespace CycleNet
open ArithmeticCycle BucketNet PosFree Arithmetic.Floors
open scoped Classical
variable {n l L : ℕ} {P : Primitive}

abbrev Bits (n : ℕ) := Fin n → Bool

theorem fits (hN : 10 ≤ N n l) (hp : EitherGrid P L)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) :
    TraceWords.Fits (words L) P (model n l L) (N n l) (M n l) := by
  have h := (fits_both hL (by omega : 0 < N n l) hn (table n l)
    (key_bound n l)).2.2 (M n l)
  rcases hp with rfl | rfl
  · exact h.1
  · exact h.2

theorem certified (hN : 10 ≤ N n l) (hl : l ≤ 2) (hp : EitherGrid P L)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) :
    Fintype.card (Bits n) = 2^n ∧
    (words L).card ≤ 2^(384 * L + 2) ∧
    TraceWords.Fits (words L) P (model n l L) (N n l) (M n l) ∧
    cost (model n l L) (384 * L + 2) = 12 * (384 * L + 2) ∧
    ∀ X Y Z : Bits n,
      Function.Injective (numericRowLabel (l := l) X Y Z) ∧
      (∀ i, numericRowLabel (l := l) X Y Z i < M n l) ∧
      (∀ (strict : Bool) (i : Fin (N n l)),
        output P (model n l L) (numericRowLabel X Y Z) i =
          if Arithmetic.Reject.Accept (M n l) strict (numericRowLabel X Y Z) i then 1 else 0) ∧
      (output P (model n l L) (numericRowLabel X Y Z) (slotEquivFin n l .target) = 0 ↔
        X = Y ∧ X = Z) := by
  refine ⟨Arithmetic.Reject.card_bits n, words_card L, fits hN hp hL hn,
    cost_exact _ _ _ _, ?_⟩
  intro X Y Z
  exact ⟨numericRowLabel_injective hN hl X Y Z, fun _ => tag_lt_M hN hl _,
    all_outputs hN hl X Y Z hp hL hn, rejection_diagonal hN hl X Y Z hp hL hn⟩

def reject (P : Primitive) (n l L : ℕ) (K : Type*) [Zero K] [One K]
    (X Y Z : Bits n) : K :=
  if output P (model n l L) (numericRowLabel X Y Z)
      (slotEquivFin n l .target) = 0 then 1 else 0

theorem reject_iff (hN : 10 ≤ N n l) (hl : l ≤ 2) (hp : EitherGrid P L)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) (K : Type*) [Zero K] [One K] (X Y Z : Bits n) :
    reject P n l L K X Y Z = if X = Y ∧ X = Z then 1 else 0 := by
  simp only [reject, rejection_diagonal hN hl X Y Z hp hL hn]

theorem diag_cut (hN : 10 ≤ N n l) (hl : l ≤ 2) (hp : EitherGrid P L)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) (K : Type*) [Field K] :
    (Matrix.of fun X Y => reject P n l L K X Y Y) = (1 : Matrix (Bits n) (Bits n) K) := by
  ext X Y
  simp [reject_iff hN hl hp hL hn, Matrix.one_apply]

/-- For a sum of wire restrictions, group all sites except the first, and
restrict the last two strings to be equal. Each summand is now supplied by
the product of its crossing alphabet sizes, called `w k` below. -/
theorem cut_capacity {ι K : Type*} [DecidableEq ι] [Field K]
    (hN : 10 ≤ N n l) (hl : l ≤ 2) (hp : EitherGrid P L)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) (s : Finset ι) (w : ι → ℕ)
    (a : ∀ k, Fin (w k) → Bits n → K) (b : ∀ k, Fin (w k) → Bits n → K)
    (h : (Matrix.of fun X Y => reject P n l L K X Y Y) =
      ∑ k ∈ s, bipartiteRes (wireMatrix (w k) K) (a k) (b k)) :
    2^n ≤ ∑ k ∈ s, w k := by
  have hi := rank_sum_bipartiteRes_wire_le s w a b
  rw [← h,diag_cut hN hl hp hL hn,Matrix.rank_one] at hi
  exact (Arithmetic.Reject.card_bits n) ▸ hi

theorem no_small_compiler {ι K : Type*} [DecidableEq ι] [Field K]
    (hN : 10 ≤ N n l) (hl : l ≤ 2) (hp : EitherGrid P L)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) (s : Finset ι) (w : ι → ℕ)
    (p r : ℕ) (hs : s.card ≤ 2 ^ r) (hw : ∀ k ∈ s, w k ≤ 2 ^ p)
    (a : ∀ k, Fin (w k) → Bits n → K) (b : ∀ k, Fin (w k) → Bits n → K)
    (h : (Matrix.of fun X Y => reject P n l L K X Y Y) =
      ∑ k ∈ s, bipartiteRes (wireMatrix (w k) K) (a k) (b k)) :
    n ≤ r + p := by
  have hc := cut_capacity hN hl hp hL hn s w a b h
  have ht : 2^n ≤ 2^(r+p) := calc
    2^n ≤ ∑ k ∈ s, w k := hc
    _ ≤ ∑ _k ∈ s, 2^p := Finset.sum_le_sum hw
    _ = s.card * 2^p := by simp
    _ ≤ 2^r * 2^p := Nat.mul_le_mul_right _ hs
    _ = 2^(r+p) := (pow_add _ _ _).symm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht

#print axioms certified
#print axioms reject_iff
#print axioms diag_cut
#print axioms cut_capacity
#print axioms no_small_compiler
end CycleNet
