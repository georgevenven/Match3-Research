import BucketNet
import Bucket
/-!
The same six-coordinate model works with floors inside each head
and with a single floor after exact normalization.
-/
noncomputable section
namespace BucketNet
open PosFree Finset Arithmetic.Bucket
open scoped Classical
variable {n L : ℕ}

def gap (L : ℕ) : ℝ := 192 * (L : ℝ)
def cut (n : ℕ) : ℝ := 1 / (2 * (n:ℝ))

private lemma selected (hL : 2 ≤ L) (hn : n ≤ 2 ^ L)
    (s : Fin n → ℝ) (a b : Fin n → Prop) (ha : ∃ j, a j)
    (ht : ∀ j, a j → s j = 0) (ho : ∀ j, ¬a j → s j ≤ -gap L) :
    ∃ (A : Finset (Fin n)) (l : ℕ),
      RowBucket n ((2 ^ L) ^ 192) A.card l ((2 : ℝ) ^ L) (gap L) A s (fun j => bit (b j))
      ∧ (0 < l ↔ ∃ j, a j ∧ b j) := by
  let A := univ.filter a
  let B := A.filter b
  have hp : A.Nonempty := by simpa [A,Finset.Nonempty] using ha
  refine ⟨A,B.card,?_,?_⟩
  · apply RowBucket.of_pow2 hL hn rfl (card_pos.mpr hp)
    · exact fun j hj => ht j (by simpa [A] using hj)
    · exact fun j hj => ho j (by simpa [A] using hj)
    · intro j
      by_cases h : b j <;> simp [bit,h]
    · rw [show B = A.filter b from rfl]
      simp [bit]
  · simp [B, A, card_pos, Finset.Nonempty]

theorem detects_fixed (hL : 2 ≤ L) (hn : n ≤ 2 ^ L) :
    Detects (fixed ((2:ℝ)^L)) n (gap L) (cut n) := by
  intro s a b ha ht ho
  obtain ⟨A,l,h,he⟩ := selected hL hn s a b ha ht ho
  exact h.fullHead_or_uniform_iff.trans he

theorem detects_outputGrid (hL : 2 ≤ L) (hn : n ≤ 2 ^ L) :
    Detects (outputGrid ((2:ℝ)^L)) n (gap L) (cut n) := by
  intro s a b ha ht ho
  obtain ⟨A,l,h,he⟩ := selected hL hn s a b ha ht ho
  exact (h.realHead_or_uniform_iff_of_sq (two_pow_192_ge_two_sq hL hn)).trans he

def physical (labels : Labels) (n L : ℕ) := net labels (gap L) (cut n)

def EitherGrid (P : Primitive) (L : ℕ) : Prop :=
  P = fixed ((2:ℝ)^L) ∨ P = outputGrid ((2:ℝ)^L)

theorem physical_eq {P : Primitive} (hp : EitherGrid P L)
    (hL : 2 ≤ L) (hn : n ≤ 2 ^ L) (labels : Labels) (x : Fin n → ℕ) (i : Fin n) :
    output P (physical labels n L) x i = if Answer labels x i then 1 else 0 := by
  apply output_eq
  · unfold gap
    positivity
  · rcases hp with rfl|rfl
    · exact detects_fixed hL hn
    · exact detects_outputGrid hL hn

#print axioms BucketNet.detects_fixed
#print axioms BucketNet.detects_outputGrid
#print axioms BucketNet.physical_eq
end BucketNet
