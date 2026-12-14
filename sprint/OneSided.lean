import RealLower
import PosFree
import TraceWords

/-!
A one-sided real comparison test.  A positive answer must certify
disjointness. The test may reject arbitrarily many disjoint pairs.
Adapted from the checkpoint GT and SplitCount proofs.
-/
noncomputable section
namespace OneSided
open Finset DisjointCounts QueryTree
variable {n h : ℕ} (E : Finset (Bits n × Bits n))

def hits (A B : Finset (Bits n)) := (A ×ˢ B).filter (· ∈ E)

private lemma hits_union_left {A₀ A₁ B : Finset (Bits n)}
    (da : Disjoint A₀ A₁) :
    #(hits E A₀ B) + #(hits E A₁ B) = #(hits E (A₀ ∪ A₁) B) := by
  have hdisj : Disjoint (hits E A₀ B) (hits E A₁ B) := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    simp only [hits, mem_filter, mem_product] at hz0 hz1
    exact Finset.disjoint_left.mp da hz0.1.1 hz1.1.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext z
  simp only [hits, mem_union, mem_filter, mem_product]
  tauto

private lemma hits_union_right {A B₀ B₁ : Finset (Bits n)}
    (db : Disjoint B₀ B₁) :
    #(hits E A B₀) + #(hits E A B₁) = #(hits E A (B₀ ∪ B₁)) := by
  have hdisj : Disjoint (hits E A B₀) (hits E A B₁) := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    simp only [hits, mem_filter, mem_product] at hz0 hz1
    exact Finset.disjoint_left.mp db hz0.1.2 hz1.1.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext z
  simp only [hits, mem_union, mem_filter, mem_product]
  tauto

theorem parts {A B A₀ A₁ B₀ B₁ : Finset (Bits n)}
    (da : Disjoint A₀ A₁) (ua : A₀ ∪ A₁ = A)
    (db : Disjoint B₀ B₁) (ub : B₀ ∪ B₁ = B) :
    #(hits E A₀ B₀) + #(hits E A₀ B₁) +
      #(hits E A₁ B₀) + #(hits E A₁ B₁) =
      #(hits E A B) := by
  rw [← ua, ← ub, ← hits_union_left E da,
    ← hits_union_right E db, ← hits_union_right E db]
  omega

def agrees (tree : Tree (Bits n) (Bits n) Prop h) (A B : Finset (Bits n)) :=
  ∀ a ∈ A, ∀ b ∈ B, tree.run a b ↔ (a,b) ∈ E

theorem count_le (A B : Finset (Bits n)) : #(hits E A B) ≤ #A * #B := by
  rw [← card_product]
  exact card_filter_le _ _

variable (hs : ∀ z ∈ E, ¬ meets z.1 z.2)
include hs

theorem leaf (P : Prop) (A B : Finset (Bits n))
    (hc : agrees E (Tree.leaf P) A B) : Potential.cap n 0 #A #B #(hits E A B) := by
  classical
  by_cases hp : P
  · exact Potential.small (count_le E A B) <| rectangle A B fun a ha b hb =>
      hs (a,b) ((hc a ha b hb).mp hp)
  · have he : hits E A B = ∅ := by
      ext z
      simp only [hits, mem_filter, mem_product, notMem_empty, iff_false]
      rintro ⟨⟨ha, hb⟩, h⟩
      exact hp ((hc z.1 ha z.2 hb).mpr h)
    rw [he, card_empty]
    exact Potential.zero _ _ _ _

theorem cap (tree : Tree (Bits n) (Bits n) Prop h) (A B : Finset (Bits n))
    (hc : agrees E tree A B) : Potential.cap n h #A #B #(hits E A B) := by
  classical
  induction tree generalizing A B with
  | leaf P => exact leaf E hs P A B hc
  | @ask h f g yes no hy hn =>
    generalize hsize : #A = m
    induction m using Nat.strong_induction_on generalizing A B with
    | h m ih =>
      subst m
      by_cases small : #A * #B ≤ 2^n
      · exact Potential.small (count_le E A B) small
      have ha : 2 ≤ #A := by
        by_contra! hl
        apply small
        have hb : #B ≤ 2^n := (card_le_univ B).trans_eq (card_bits n)
        simpa using Nat.mul_le_mul (show #A ≤ 1 by omega) hb
      obtain ⟨A₀, A₁, w, da, ua, h0, h1, low, high⟩ := MedianSplit.split A f ha
      let B₀ := B.filter (fun b => g b ≤ w)
      let B₁ := B \ B₀
      have db : Disjoint B₀ B₁ := disjoint_sdiff
      have ub : B₀ ∪ B₁ = B := union_sdiff_of_subset (filter_subset _ _)
      have a0 : A₀ ⊆ A := ua ▸ subset_union_left
      have a1 : A₁ ⊆ A := ua ▸ subset_union_right
      have b0 : B₀ ⊆ B := filter_subset _ _
      have b1 : B₁ ⊆ B := sdiff_subset
      have ca : #A₀ + #A₁ = #A := (card_union_of_disjoint da).symm.trans (congrArg card ua)
      have cb : #B₀ + #B₁ = #B := (card_union_of_disjoint db).symm.trans (congrArg card ub)
      refine Potential.combine ca cb (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_ge small)) h0 h1 (parts E da ua db ub)
        (ih #A₀ (by omega) A₀ B₀ (fun a haa b hbb => hc a (a0 haa) b (b0 hbb)) rfl)
        (hn A₀ B₁ ?_) (hy A₁ B₀ ?_)
        (ih #A₁ (by omega) A₁ B₁ (fun a haa b hbb => hc a (a1 haa) b (b1 hbb)) rfl)
      · intro a haa b hbb
        have ht : ¬ g b ≤ f a := fun hba => (mem_sdiff.mp hbb).2
          (mem_filter.mpr ⟨b1 hbb, hba.trans (low a haa)⟩)
        simpa only [Tree.run, if_neg ht] using hc a (a0 haa) b (b1 hbb)
      · intro a haa b hbb
        have ht : g b ≤ f a := (mem_filter.mp hbb).2.trans (high a haa)
        simpa only [Tree.run, if_pos ht] using hc a (a1 haa) b (b0 hbb)

theorem mass (tree : Tree (Bits n) (Bits n) Prop h)
    (hc : ∀ a b, tree.run a b ↔ (a,b) ∈ E) :
    (#E)^9 ≤ 16384^n * (100^9)^h := by
  have hh := cap E hs tree univ univ (fun a _ b _ => hc a b)
  have he : hits E univ univ = E := by ext z; simp [hits]
  rw [Potential.cap, he, card_univ, card_bits] at hh
  calc
    _ ≤ _ := hh
    _ = (16 * (2 * 2)^5)^n * (100^9)^h := by
      rw [← mul_pow (2 : ℕ) 2 n, mul_pow 16, ← pow_mul (2*2 : ℕ) 5, Nat.mul_comm 5 n, pow_mul]
      ring
    _ = _ := by norm_num

end OneSided
