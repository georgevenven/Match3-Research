import Potential
import QueryTree
import MedianSplit
import SplitCount

/-!
A self-contained deterministic real-comparison lower bound for set
intersection, including fully adaptive queries and ties.
-/
namespace GT
open Finset DisjointCounts QueryTree

variable {n h : ℕ}

def correctOn (tree : Tree (Bits n) (Bits n) Prop h) (A B : Finset (Bits n)) :=
  ∀ a ∈ A, ∀ b ∈ B, tree.run a b ↔ meets a b

theorem count_le (A B : Finset (Bits n)) : #(disjointPairs A B) ≤ #A * #B := by
  classical
  rw [← card_product]
  exact card_filter_le _ _

theorem leaf (P : Prop) (A B : Finset (Bits n))
    (hc : correctOn (Tree.leaf P) A B) : Potential.cap n 0 #A #B #(disjointPairs A B) := by
  classical
  by_cases hp : P
  · have he : disjointPairs A B = ∅ := by
      ext z
      simp only [disjointPairs, mem_filter, mem_product, notMem_empty, iff_false]
      rintro ⟨⟨ha, hb⟩, h⟩
      exact h ((hc z.1 ha z.2 hb).mp hp)
    rw [he, card_empty]
    exact Potential.zero _ _ _ _
  · exact Potential.small (count_le A B) <| rectangle A B fun a ha b hb hh =>
      hp ((hc a ha b hb).mpr hh)

theorem cap (tree : Tree (Bits n) (Bits n) Prop h) (A B : Finset (Bits n))
    (hc : correctOn tree A B) : Potential.cap n h #A #B #(disjointPairs A B) := by
  classical
  induction tree generalizing A B with
  | leaf P => exact leaf P A B hc
  | @ask h f g yes no hy hn =>
    generalize hsize : #A = m
    induction m using Nat.strong_induction_on generalizing A B with
    | h m ih =>
      subst m
      by_cases small : #A * #B ≤ 2^n
      · exact Potential.small (count_le A B) small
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
      refine Potential.combine ca cb (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_ge small)) h0 h1 (SplitCount.parts da ua db ub)
        (ih #A₀ (by omega) A₀ B₀ (fun a haa b hbb => hc a (a0 haa) b (b0 hbb)) rfl)
        (hn A₀ B₁ ?_) (hy A₁ B₀ ?_)
        (ih #A₁ (by omega) A₁ B₁ (fun a haa b hbb => hc a (a1 haa) b (b1 hbb)) rfl)
      · intro a haa b hbb
        have ht : ¬ g b ≤ f a := fun hba => (mem_sdiff.mp hbb).2
          (mem_filter.mpr ⟨b1 hbb, hba.trans (low a haa)⟩)
        simpa only [Tree.run, ite_eq_right ht] using hc a (a0 haa) b (b1 hbb)
      · intro a haa b hbb
        have ht : g b ≤ f a := (mem_filter.mp hbb).2.trans (high a haa)
        simpa only [Tree.run, ite_eq_left ht] using hc a (a1 haa) b (b0 hbb)

theorem lower (tree : Tree (Bits n) (Bits n) Prop h)
    (hc : ∀ a b, tree.run a b ↔ meets a b) : n ≤ 256*h := by
  have hcap := cap tree univ univ (fun a _ b _ => hc a b)
  rw [all_count, card_univ, card_bits] at hcap
  exact Potential.root hcap

end GT
