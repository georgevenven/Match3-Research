import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace RepeatRank
open Matrix Finset Module
open scoped Classical

variable {I J C F : Type} [Fintype I] [Fintype J] [Fintype C] [Field F]

theorem rows (A : Matrix I J F) :
    ∃ u : Fin A.rank → I, (A.submatrix u id).rank = A.rank := by
  have hex := Submodule.exists_fun_fin_finrank_span_eq F (Set.range A.row)
  rw [← A.rank_eq_finrank_span_row] at hex
  obtain ⟨g, hg, _, h⟩ := hex
  choose u hu using hg
  refine ⟨u, ?_⟩
  have he : (A.submatrix u id).row = g := funext hu
  have hi : LinearIndependent F (A.submatrix u id).row := by rw [he]; exact h
  rw [hi.rank_matrix, Fintype.card_fin]


/-- Removing the column classes that have no clean copy can cost at most
their number in rank. -/
theorem keep_rank (A : Matrix I J F) (B : Matrix I (J × C) F)
    (bad : Finset J) (h : ∀ j, j ∉ bad → ∃ c, ∀ i, B i (j,c) = A i j) :
    A.rank ≤ B.rank + bad.card := by
  let U := Submodule.span F (Set.range B.col)
  let V := Submodule.span F (Set.range (fun j : bad ↦ A.col j.val))
  have sub : Submodule.span F (Set.range A.col) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ bad
    · apply (le_sup_right : V ≤ U ⊔ V)
      exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
    · obtain ⟨c, hc⟩ := h j hj
      apply (le_sup_left : U ≤ U ⊔ V)
      exact Submodule.subset_span ⟨(j,c),funext hc⟩
  have hv : finrank F V ≤ bad.card := by
    simpa only [Fintype.card_coe] using
      (finrank_range_le_card (R := F) (fun j : bad ↦ A.col j.val))
  rw [A.rank_eq_finrank_span_cols, B.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono sub).trans ?_
  change finrank F (U ⊔ V : Submodule F (I → F)) ≤ finrank F U + bad.card
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

/-- Arbitrary per-row errors. The fit need not respect copy symmetry. -/
theorem rank_bound (A : Matrix I J F) (B : Matrix I (J × C) F)
    {b : ℕ} (E : I → Finset (J × C)) (hcard : ∀ i, (E i).card ≤ b)
    (hgood : ∀ i j c, (j,c) ∉ E i → B i (j,c) = A i j) :
    Fintype.card C * A.rank ≤ Fintype.card C * B.rank + A.rank * b := by
  obtain ⟨u,hu⟩ := rows A
  let U := univ.biUnion (fun i ↦ E (u i))
  have hU : U.card ≤ A.rank * b := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i : Fin A.rank, b := sum_le_sum fun i _ ↦ hcard (u i)
      _ = _ := by simp
  let bad := univ.filter fun j ↦ ∀ c : C, (j,c) ∈ U
  have hb : Fintype.card C * bad.card ≤ A.rank * b := by
    have hsub : bad ×ˢ (univ : Finset C) ⊆ U := by
      rintro ⟨j,c⟩ hc
      exact (mem_filter.mp (mem_product.mp hc).1).2 c
    rw [Nat.mul_comm, ← card_univ, ← card_product]
    exact (card_le_card hsub).trans hU
  have hk : (A.submatrix u id).rank ≤ (B.submatrix u id).rank + bad.card := by
    apply keep_rank
    intro j hj
    simp only [bad, mem_filter, mem_univ, true_and, not_forall] at hj
    obtain ⟨c,hc⟩ := hj
    refine ⟨c, fun i ↦ hgood (u i) j c ?_⟩
    intro h
    exact hc (mem_biUnion.mpr ⟨i, mem_univ i, h⟩)
  rw [hu] at hk
  have hB : (B.submatrix u id).rank ≤ B.rank :=
    Matrix.rank_submatrix_le u (Equiv.refl _) B
  calc
    _ ≤ Fintype.card C * (B.rank + bad.card) :=
      Nat.mul_le_mul_left _ (hk.trans (Nat.add_le_add_right hB _))
    _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add_left hb _

theorem rank_le_twice (A : Matrix I J F) (B : Matrix I (J × C) F)
    {b : ℕ} (E : I → Finset (J × C)) (hcard : ∀ i, (E i).card ≤ b)
    (hgood : ∀ i j c, (j,c) ∉ E i → B i (j,c) = A i j)
    (hpos : 0 < Fintype.card C) (hsize : 2 * b ≤ Fintype.card C) :
    A.rank ≤ 2 * B.rank := by
  have hh := rank_bound A B E hcard hgood
  apply Nat.le_of_mul_le_mul_left _ hpos
  have hm := Nat.mul_le_mul_left A.rank hsize
  rw [Nat.mul_comm A.rank (Fintype.card C), ← Nat.mul_assoc, Nat.mul_comm A.rank 2,
      Nat.mul_assoc 2] at hm
  rw [Nat.mul_left_comm]
  omega

end RepeatRank
