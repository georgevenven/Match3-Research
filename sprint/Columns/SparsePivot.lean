import RepeatRank

/-!
A rank argument for row overflow in a sparse correction list. It applies to
*every* candidate space, including the ones chosen in an incorrect certificate.
No assumption relates the two approximations except closeness to a common
observed matrix on their respective unflagged entries.
-/
noncomputable section
namespace SparsePivot
open Finset Matrix Module
open scoped Classical

variable {I J F : Type} [Fintype J] [Field F]

theorem sum_column_counts (T : Finset I) (e : I → Finset J) :
    (∑ j : J, (T.filter (fun i ↦ j ∈ e i)).card) = ∑ i ∈ T, (e i).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter, filter_univ_mem]

/-- On a set of overflowing rows find a nonzero column having small support. -/
theorem exists_pivot (D : Matrix I J F) (T : Finset I) (hne : T.Nonempty)
    (a b : I → Finset J) {k u : ℕ}
    (ha : ∀ i ∈ T, (a i).card ≤ k)
    (hb : ∀ i ∈ T, 2*k < (b i).card)
    (hcol : ∀ j, (T.filter (fun i ↦ j ∈ b i)).card ≤ u)
    (he : ∀ i ∈ T, ∀ j, j ∉ a i → (D i j ≠ 0 ↔ j ∈ b i)) :
    ∃ j, (∃ i ∈ T, D i j ≠ 0) ∧ (T.filter (fun i ↦ D i j ≠ 0)).card < 2*u := by
  let c (i : I) := b i \ a i
  have hsum : ∑ j : J, (T.filter (fun i ↦ j ∈ a i)).card <
      ∑ j : J, (T.filter (fun i ↦ j ∈ c i)).card := by
    rw [sum_column_counts, sum_column_counts]
    apply sum_lt_sum_of_nonempty hne
    intro i hi
    have hi1 := ha i hi
    have hi2 := hb i hi
    have hi3 := card_sdiff_add_card_inter (b i) (a i)
    have hi4 := card_le_card (inter_subset_right (s₁ := b i) (s₂ := a i))
    dsimp [c]
    omega
  obtain ⟨j,_,hj⟩ := exists_lt_of_sum_lt hsum
  have hcsub : T.filter (fun i ↦ j ∈ c i) ⊆ T.filter (fun i ↦ j ∈ b i) := by
    intro i hi
    obtain ⟨hit,hic⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hit,(mem_sdiff.mp hic).1⟩
  have hsmall := (card_le_card hcsub).trans (hcol j)
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hj)
  obtain ⟨hit,hic⟩ := mem_filter.mp hi
  obtain ⟨hib,hia⟩ := mem_sdiff.mp hic
  refine ⟨j, ⟨i,hit,(he i hit j hia).mpr hib⟩, ?_⟩
  have hsub : T.filter (fun i ↦ D i j ≠ 0) ⊆
      T.filter (fun i ↦ j ∈ a i) ∪ T.filter (fun i ↦ j ∈ c i) := by
    intro x hx
    obtain ⟨hxt,hxD⟩ := mem_filter.mp hx
    by_cases hx' : j ∈ a x
    · exact mem_union_left _ (mem_filter.mpr ⟨hxt,hx'⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨hxt,mem_sdiff.mpr ⟨(he x hxt j hx').mp hxD,hx'⟩⟩)
  exact lt_of_le_of_lt ((card_le_card hsub).trans (card_union_le _ _)) (by omega)

def rowSpace (D : Matrix I J F) (T : Finset I) :=
  Submodule.span F (D.row '' (T : Set I))

omit [Fintype J] in
theorem smaller_space (D : Matrix I J F) (T : Finset I) (j : J)
    (hne : ∃ i ∈ T, D i j ≠ 0) :
    rowSpace D (T.filter (fun i ↦ D i j = 0)) < rowSpace D T := by
  apply lt_of_le_not_ge
  · exact Submodule.span_mono (Set.image_mono (show
        ((T.filter (fun i ↦ D i j = 0)) : Set I) ⊆ (T : Set I)
      from fun _ hi ↦ (mem_filter.mp hi).1))
  · intro hsub
    have hz : rowSpace D (T.filter (fun i ↦ D i j = 0)) ≤
        LinearMap.ker (LinearMap.proj j : (J → F) →ₗ[F] F) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    obtain ⟨i,hit,hij⟩ := hne
    exact hij (hz (hsub (Submodule.subset_span (show D.row i ∈ D.row '' (T : Set I)
      from ⟨i,hit,rfl⟩))))

theorem overflow_bound (D : Matrix I J F) (a b : I → Finset J) {k u : ℕ}
    (ha : ∀ i, (a i).card ≤ k)
    (he : ∀ i j, j ∉ a i → (D i j ≠ 0 ↔ j ∈ b i))
    (T : Finset I) (hb : ∀ i ∈ T, 2*k < (b i).card)
    (hcol : ∀ j, (T.filter (fun i ↦ j ∈ b i)).card ≤ u) :
    T.card ≤ (2*u-1) * finrank F (rowSpace D T) := by
  induction T using Finset.strongInductionOn
  · rename_i T ih
    rcases T.eq_empty_or_nonempty with h0|hn
    · simp [h0]
    obtain ⟨j,hj,hsmall⟩ := exists_pivot D T hn a b (fun i _ ↦ ha i) hb hcol
      (fun i _ ↦ he i)
    let T' := T.filter (fun i ↦ D i j = 0)
    have hsub : T' ⊆ T := filter_subset _ _
    have hstrict : T' ⊂ T := by
      refine ⟨hsub, ?_⟩
      intro hh
      obtain ⟨i,hit,hij⟩ := hj
      exact hij (mem_filter.mp (hh hit)).2
    have hrec := ih T' hstrict (fun i hi ↦ hb i (hsub hi))
      (fun z ↦ (card_le_card (filter_subset_filter (fun i ↦ z ∈ b i) hsub)).trans (hcol z))
    have hr : finrank F (rowSpace D T') < finrank F (rowSpace D T) :=
      Submodule.finrank_lt_finrank_of_lt (smaller_space D T j hj)
    have hstep := Nat.mul_le_mul_left (2*u-1) hr
    rw [Nat.mul_succ] at hstep
    have hsize : T'.card + (T.filter (fun i ↦ D i j ≠ 0)).card = T.card := by
      exact filter_card_add_filter_neg_card_eq_card (s := T) (fun i ↦ D i j = 0)
    omega

variable [Fintype I]
theorem rank_sub_le (B C : Matrix I J F) : (B-C).rank ≤ B.rank + C.rank := by
  let U := Submodule.span F (Set.range B.row)
  let V := Submodule.span F (Set.range C.row)
  have hsub : Submodule.span F (Set.range (B-C).row) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hb : B.row i ∈ U := Submodule.subset_span ⟨i,rfl⟩
    have hc : C.row i ∈ V := Submodule.subset_span ⟨i,rfl⟩
    exact Submodule.sub_mem _ ((le_sup_left : U ≤ U ⊔ V) hb)
      ((le_sup_right : V ≤ U ⊔ V) hc)
  rw [Matrix.rank_eq_finrank_span_row, B.rank_eq_finrank_span_row, C.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono hsub).trans
    (by have hh := Submodule.finrank_sup_add_finrank_inf_eq U V
        change finrank F (U ⊔ V : Submodule F (J → F)) ≤ finrank F U + finrank F V
        omega)

/-- If the true fit B has at most k errors per row and an arbitrary guess C
has at most u errors per column, few rows have more than 2k errors for C. -/
theorem few_overflows (A B C : Matrix I J F) {k u : ℕ}
    (hB : ∀ i, (univ.filter (fun j ↦ A i j ≠ B i j)).card ≤ k)
    (hC : ∀ j, (univ.filter (fun i ↦ A i j ≠ C i j)).card ≤ u) :
    (univ.filter (fun i ↦ 2*k < (univ.filter (fun j ↦ A i j ≠ C i j)).card)).card
      ≤ (2*u-1) * (B.rank + C.rank) := by
  let a (i : I) := univ.filter (fun j ↦ A i j ≠ B i j)
  let b (i : I) := univ.filter (fun j ↦ A i j ≠ C i j)
  let T := univ.filter (fun i ↦ 2*k < (b i).card)
  have he : ∀ i j, j ∉ a i → ((B-C) i j ≠ 0 ↔ j ∈ b i) := by
    intro i j hj
    have hab : A i j = B i j := by simpa [a] using hj
    simp only [b,mem_filter,mem_univ,true_and,hab,Matrix.sub_apply,sub_ne_zero]
  have hc : ∀ j, (T.filter (fun i ↦ j ∈ b i)).card ≤ u := by
    intro j
    refine (card_le_card ?_).trans (hC j)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hi).2).2⟩
  have hm : rowSpace (B-C) T ≤ Submodule.span F (Set.range (B-C).row) :=
    Submodule.span_mono (Set.image_subset_range _ _)
  have hmr := Submodule.finrank_mono hm
  rw [← Matrix.rank_eq_finrank_span_row] at hmr
  exact (overflow_bound (B-C) a b hB he T (fun _ hi ↦ (mem_filter.mp hi).2) hc).trans
    (Nat.mul_le_mul_left _ (hmr.trans (rank_sub_le B C)))

end SparsePivot
#print axioms SparsePivot.few_overflows
