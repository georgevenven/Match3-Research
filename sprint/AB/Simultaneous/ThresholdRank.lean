import Rectangles
import Subsets
import Compression

/-!
The all-subset real threshold theorem. Every requested cell uses its own
real affine-bilinear score with unrestricted coefficients. Only the mixed
coefficients enter the rank. The inner dimension is the cardinality of K.
-/
noncomputable section
namespace Simultaneous
open Finset
open scoped BigOperators

variable {I J K Z : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype Z]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]

def left (z : I × J) (k : K) := (z.1,k)
def right (z : I × J) (k : K) := (z.2,k)

def Threshold (z : I × J) (A : (I × K) × (J × K) → ℝ) : Prop :=
  ∃ u v c, Realizes (left z) (right z) A u v c

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
lemma left_inj (z : I × J) : Function.Injective (left (K := K) z) :=
  fun _ _ h => congrArg Prod.snd h

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
lemma right_inj (z : I × J) : Function.Injective (right (K := K) z) :=
  fun _ _ h => congrArg Prod.snd h

variable {z : I × J} {A : (I × K) × (J × K) → ℝ}

omit [DecidableEq K] in
theorem Threshold.positive (h : Threshold z A) (hn : 2 < Fintype.card K) :
    0 < ∑ k, A (left z k,right z k) := by
  classical
  obtain ⟨u,v,c,hs⟩ := h
  exact anchor_diag (left_inj z) (right_inj z) hs univ (by simpa using hn)

theorem Threshold.part (h : Threshold z A) (U : Finset I) (V : Finset J)
    (s : I → Bool) (t : J → Bool) (h0 : z.1 ∈ U → z.2 ∉ V)
    (L : Finset K) (hL : 2 < L.card) :
    |(L.card - (2:ℝ)) * ∑ k ∈ univ \ L, rectPart A U V s t k| ≤
      2 * ∑ k ∈ L, A (left z k,right z k) := by
  obtain ⟨u,v,c,hs⟩ := h
  rw [← inner_average, mul_expect]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty (fun r _ => ?_))
  refine signed_rect (left_inj z) (right_inj z) hs L hL (block U L) (block V L)
    (combine s r) (combine t r) ?_ ?_ ?_
  · intro k hk
    simp [block,left,hk]
  · intro k hk
    simp [block,right,hk]
  · intro k hk
    have hu : z.1 ∈ U := (mem_product.mp hk).1
    exact fun hv => h0 hu (mem_product.mp hv).1

theorem Threshold.trace_rect (h : Threshold z A) (U : Finset I) (V : Finset J)
    (s : I → Bool) (t : J → Bool) (h0 : z.1 ∈ U → z.2 ∉ V)
    (k : ℕ) (hk : 2 < k) (hn : k < Fintype.card K) :
    |∑ i, ∑ j, (∑ l, A ((i,l),(j,l))) * (signing U s i * signing V t j)| ≤
      anchorFactor (Fintype.card K) k * ∑ l, A (left z l,right z l) := by
  have hh := average_anchors k hk hn (rectPart A U V s t)
    (fun l => A (left z l,right z l)) (by
      intro L hL
      have ht := h.part U V s t h0 L (hL.symm ▸ hk)
      rw [hL] at ht
      exact ht)
  have he : (∑ l, rectPart A U V s t l) =
      ∑ i, ∑ j, (∑ l, A ((i,l),(j,l))) * (signing U s i * signing V t j) := by
    unfold rectPart
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    rw [sum_comm]
    simp only [sum_mul]
  rw [he] at hh
  exact hh

omit [DecidableEq K] [Fintype K] in
lemma split_off (B : I × J → ℝ) (z : I × J) (s : I → Bool) (t : J → Bool) :
    (∑ i, ∑ j, off z B (i,j) * (sg s i * sg t j)) =
    (∑ i, ∑ j, B (i,j) * (signing (univ.erase z.1) s i * signing univ t j)) +
    ∑ i, ∑ j, B (i,j) * (signing {z.1} s i * signing (univ.erase z.2) t j) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  rcases z with ⟨a,b⟩
  by_cases hi : i = a <;> by_cases hj : j = b <;> simp [off,signing,hi,hj]

theorem Threshold.sign_bound (h : Threshold z A) (k : ℕ) (hk : 2 < k)
    (hn : k < Fintype.card K) :
    SignedBound (off z (fun p => ∑ l, A ((p.1,l),(p.2,l))))
      ((2*anchorFactor (Fintype.card K) k) * ∑ l, A (left z l,right z l)) := by
  intro s t
  rw [split_off, mul_assoc, two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (h.trace_rect (univ.erase z.1) univ s t (by simp) k hk hn)
    (h.trace_rect {z.1} (univ.erase z.2) s t (by simp) k hk hn))

def loss (n k : ℕ) : ℝ := (4*anchorFactor n k)^4

/-- The rank can miss at most a fourth power fraction of the query count. -/
theorem real_threshold_rank (f : Z → I × J) (hf : Function.Injective f)
    (M : Mixed I J K Z) (h : ∀ i, Threshold (f i) (M i))
    (k : ℕ) (hk : 2 < k) (hn : k < Fintype.card K) :
    (Fintype.card Z : ℝ) ≤ M.rank + Fintype.card Z * loss (Fintype.card K) k := by
  have hr := mixed_rank f hf M (2*anchorFactor (Fintype.card K) k)
    (fun i => (h i).positive (hk.trans hn)) (fun i => (h i).sign_bound k hk hn)
  rw [← mul_assoc (2:ℝ) 2,show (2:ℝ)*2=4 by norm_num] at hr
  exact hr

/-- Full row rank when the allowed deficit is strictly less than one. -/
theorem real_threshold_full (f : Z → I × J) (hf : Function.Injective f)
    (M : Mixed I J K Z) (h : ∀ i, Threshold (f i) (M i))
    (k : ℕ) (hk : 2 < k) (hn : k < Fintype.card K)
    (hs : Fintype.card Z * loss (Fintype.card K) k < 1) :
    M.rank = Fintype.card Z := by
  refine le_antisymm (Matrix.rank_le_card_height M) ?_
  have hr := real_threshold_rank f hf M h k hk hn
  by_contra! ht
  have he : (M.rank : ℝ) + 1 ≤ Fintype.card Z := by exact_mod_cast ht
  linarith

#print axioms Threshold.positive
#print axioms Threshold.trace_rect
#print axioms Threshold.sign_bound
#print axioms real_threshold_rank
#print axioms real_threshold_full

end Simultaneous
