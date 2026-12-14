import DisjointCounts

namespace SplitCount

open Finset DisjointCounts

private lemma disjointPairs_union_left {n : ℕ} {A₀ A₁ B : Finset (Bits n)}
    (da : Disjoint A₀ A₁) :
    #(disjointPairs A₀ B) + #(disjointPairs A₁ B) = #(disjointPairs (A₀ ∪ A₁) B) := by
  have hdisj : Disjoint (disjointPairs A₀ B) (disjointPairs A₁ B) := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    simp only [disjointPairs, mem_filter, mem_product] at hz0 hz1
    exact Finset.disjoint_left.mp da hz0.1.1 hz1.1.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext z
  simp only [disjointPairs, mem_union, mem_filter, mem_product]
  tauto

private lemma disjointPairs_union_right {n : ℕ} {A B₀ B₁ : Finset (Bits n)}
    (db : Disjoint B₀ B₁) :
    #(disjointPairs A B₀) + #(disjointPairs A B₁) = #(disjointPairs A (B₀ ∪ B₁)) := by
  have hdisj : Disjoint (disjointPairs A B₀) (disjointPairs A B₁) := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    simp only [disjointPairs, mem_filter, mem_product] at hz0 hz1
    exact Finset.disjoint_left.mp db hz0.1.2 hz1.1.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext z
  simp only [disjointPairs, mem_union, mem_filter, mem_product]
  tauto

theorem parts {n : ℕ} {A B A₀ A₁ B₀ B₁ : Finset (Bits n)}
    (da : Disjoint A₀ A₁) (ua : A₀ ∪ A₁ = A)
    (db : Disjoint B₀ B₁) (ub : B₀ ∪ B₁ = B) :
    #(disjointPairs A₀ B₀) + #(disjointPairs A₀ B₁) +
      #(disjointPairs A₁ B₀) + #(disjointPairs A₁ B₁) =
      #(disjointPairs A B) := by
  rw [← ua, ← ub, ← disjointPairs_union_left da,
    ← disjointPairs_union_right db, ← disjointPairs_union_right db]
  omega

end SplitCount
