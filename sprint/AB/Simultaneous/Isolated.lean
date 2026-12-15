import ThresholdRank

/-!
If the sign is known whenever exactly one inner position overlaps,
the same trace bound applies to a ternary bilinear test. The next
module obtains this test by exchanging two choices of a witness.
-/

noncomputable section
namespace Simultaneous
open Finset

variable {I J K Z X Y : Type*}

def ternary (f : X → ℝ) := ∀ i, f i = 0 ∨ f i = 1 ∨ f i = -1

lemma ternary.neg {f : X → ℝ} (h : ternary f) : ternary (-f) := by
  intro i
  rcases h i with h|h|h <;> simp [h]

def spike [DecidableEq X] (i : X) (x : X) : ℝ := if x = i then 1 else 0

lemma ternary.add_spike [DecidableEq X] {f : X → ℝ} (h : ternary f)
    (i : X) (hi : f i = 0) : ternary (f + spike i) := by
  intro j
  by_cases hj : j = i
  · simp [hj,hi,spike]
  · simpa [spike,hj] using h j

lemma ternary_signing [DecidableEq X] (U : Finset X) (s : X → Bool) :
    ternary (signing U s) := by
  intro i
  by_cases hi : i ∈ U <;> cases hs : s i <;> simp [signing,sg,hi,hs]

variable [Fintype X] [Fintype Y] (A : X × Y → ℝ) (f : X → ℝ) (g : Y → ℝ)

lemma mixed_neg_left : mixed A (-f) g = - mixed A f g := by
  simp [mixed,neg_mul,sum_neg_distrib]

lemma mixed_neg_right : mixed A f (-g) = - mixed A f g := by
  simp [mixed,mul_neg,neg_mul,sum_neg_distrib]

lemma mixed_spike [DecidableEq X] [DecidableEq Y] (x : X) (y : Y) :
    mixed A (spike x) (spike y) = A (x,y) := by
  simp [mixed,spike,ite_mul]

variable [Fintype I] [Fintype J] [Fintype K] [Fintype Z]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {z : I × J} {C : (I × K) × (J × K) → ℝ}

/-- A positive sign on ternary inputs that overlap just once in the
queried row and column, with both signs positive at that coordinate. -/
def Isolated (z : I × J) (C : (I × K) × (J × K) → ℝ) : Prop :=
  ∀ k a b, ternary a → ternary b → a (left z k) = 1 → b (right z k) = 1 →
    (∀ l, l ≠ k → a (left z l) = 0 ∨ b (right z l) = 0) → 0 < mixed C a b

lemma Isolated.augment (h : Isolated z C) (k : K) (a : I × K → ℝ) (b : J × K → ℝ)
    (ha : ternary a) (hb : ternary b) (hx : a (left z k) = 0) (hy : b (right z k) = 0)
    (h0 : ∀ l, a (left z l) = 0 ∨ b (right z l) = 0) :
    0 < mixed C (a + spike (left z k)) (b + spike (right z k)) := by
  refine h k _ _ (ha.add_spike _ hx) (hb.add_spike _ hy)
    (by simp [spike,hx]) (by simp [spike,hy]) ?_
  intro l hl
  simpa [spike,left,right,hl] using h0 l

theorem Isolated.bound (h : Isolated z C) (k : K) (a : I × K → ℝ) (b : J × K → ℝ)
    (ha : ternary a) (hb : ternary b) (hx : a (left z k) = 0) (hy : b (right z k) = 0)
    (h0 : ∀ l, a (left z l) = 0 ∨ b (right z l) = 0) :
    |mixed C a b| < C (left z k,right z k) := by
  have h₁ := h.augment k a b ha hb hx hy h0
  have h₂ := h.augment k (-a) b ha.neg hb (by simp [hx]) hy (by simpa)
  have h₃ := h.augment k a (-b) ha hb.neg hx (by simp [hy]) (by simpa)
  have h₄ := h.augment k (-a) (-b) ha.neg hb.neg (by simp [hx]) (by simp [hy]) (by simpa)
  simp only [mixed_add_left,mixed_add_right,mixed_neg_left,mixed_neg_right,
    mixed_spike] at h₁ h₂ h₃ h₄
  exact abs_lt.mpr ⟨by linarith only [h₁,h₄],by linarith only [h₂,h₃]⟩

theorem Isolated.positive (h : Isolated z C) (k : K) : 0 < C (left z k,right z k) := by
  exact (abs_nonneg _).trans_lt (h.bound k 0 0 (by simp [ternary]) (by simp [ternary])
    rfl rfl (by simp))

theorem Isolated.part (h : Isolated z C) (U : Finset I) (V : Finset J)
    (s : I → Bool) (t : J → Bool) (h0 : z.1 ∈ U → z.2 ∉ V) (k : K) :
    |∑ l ∈ univ \ {k}, rectPart C U V s t l| ≤ C (left z k,right z k) := by
  rw [← inner_average]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty (fun r _ => ?_))
  refine (h.bound k _ _ (ternary_signing _ _) (ternary_signing _ _)
    (by simp [signing,block,left]) (by simp [signing,block,right]) ?_).le
  intro l
  by_cases hu : z.1 ∈ U
  · exact Or.inr (by simp [signing,block,right,h0 hu])
  · exact Or.inl (by simp [signing,block,left,hu])

lemma sum_except_one (g : K → ℝ) :
    (∑ k : K, ∑ l ∈ univ \ {k}, g l) = ((Fintype.card K:ℝ)-1) * ∑ l, g l := by
  have he (k : K) : ∑ l ∈ univ \ {k}, g l = (∑ l, g l) - g k := by
    rw [sdiff_singleton_eq_erase,eq_sub_iff_add_eq]
    exact sum_erase_add _ _ (mem_univ k)
  simp_rw [he]
  simp [sum_sub_distrib,sub_mul]

theorem Isolated.trace_rect (h : Isolated z C) (U : Finset I) (V : Finset J)
    (s : I → Bool) (t : J → Bool) (h0 : z.1 ∈ U → z.2 ∉ V)
    (hn : 1 < Fintype.card K) :
    |∑ i, ∑ j, (∑ l, C ((i,l),(j,l))) * (signing U s i * signing V t j)| ≤
      (1 / ((Fintype.card K:ℝ) - 1)) * ∑ l, C (left z l,right z l) := by
  have hp : (0:ℝ) < Fintype.card K - 1 := sub_pos.mpr (by exact_mod_cast hn)
  have he : (∑ l, rectPart C U V s t l) =
      ∑ i, ∑ j, (∑ l, C ((i,l),(j,l))) * (signing U s i * signing V t j) := by
    unfold rectPart
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    rw [sum_comm]
    simp only [sum_mul]
  rw [← he,div_mul_eq_mul_div,one_mul,le_div_iff₀ hp,mul_comm,
    ← abs_of_pos hp,← abs_mul,← sum_except_one]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k _ => h.part U V s t h0 k))

theorem Isolated.sign_bound (h : Isolated z C) (hn : 1 < Fintype.card K) :
    SignedBound (off z (fun p => ∑ l, C ((p.1,l),(p.2,l))))
      ((2/((Fintype.card K:ℝ) - 1)) * ∑ l, C (left z l,right z l)) := by
  intro s t
  rw [split_off,show (2:ℝ) = 1+1 by norm_num,add_div,add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (h.trace_rect (univ.erase z.1) univ s t (by simp) hn)
    (h.trace_rect {z.1} (univ.erase z.2) s t (by simp) hn))

def pairLoss (m : ℕ) : ℝ := (4 / ((m:ℝ) - 1))^4

theorem isolated_rank (f : Z → I × J) (hf : Function.Injective f)
    (M : Mixed I J K Z) (h : ∀ i, Isolated (f i) (M i)) (hn : 1 < Fintype.card K) :
    (Fintype.card Z : ℝ) ≤ M.rank + Fintype.card Z * pairLoss (Fintype.card K) := by
  have hn' : 0 < Fintype.card K := Nat.zero_lt_of_lt hn
  have hr := mixed_rank f hf M (2/((Fintype.card K:ℝ)-1))
    (fun i => sum_pos (fun l _ => (h i).positive l) (card_pos.mp (by simpa using hn')))
    (fun i => (h i).sign_bound hn)
  rw [← mul_div_assoc,show (2:ℝ)*2=4 by norm_num] at hr
  exact hr

#print axioms Isolated.bound
#print axioms Isolated.positive
#print axioms Isolated.trace_rect
#print axioms isolated_rank

end Simultaneous
