import Mathlib.Analysis.Fourier.ZMod

noncomputable section
namespace ImageTail
open Finset
open scoped Classical

private lemma exists_rep_set {α : Type} [DecidableEq α] {K u : ℕ} (R : Finset α)
    (hn : #R = 2 * u) (f : α → Fin K) (hf : #(R.image f) ≤ u) :
    ∃ A ∈ R.powersetCard u, ∀ x ∈ R \ A, f x ∈ A.image f := by
  let A0 : Finset α :=
    (R.image f).attach.image fun y => Classical.choose (mem_image.mp y.2)
  have hA0_sub : A0 ⊆ R := by
    intro x hx
    rcases mem_image.mp hx with ⟨y, _, rfl⟩
    exact (Classical.choose_spec (mem_image.mp y.2)).1
  have hA0_card : #A0 ≤ u :=
    card_image_le.trans (by simpa using hf)
  have hdiff : u - #A0 ≤ #(R \ A0) := by
    rw [card_sdiff, inter_eq_left.mpr hA0_sub, hn]
    omega
  obtain ⟨P, hP_sub, hP_card⟩ := exists_subset_card_eq hdiff
  have hdisj : Disjoint A0 P :=
    disjoint_left.mpr fun x hxA hxP => (mem_sdiff.mp (hP_sub hxP)).2 hxA
  refine ⟨A0 ∪ P, mem_powersetCard.mpr ⟨union_subset hA0_sub (hP_sub.trans sdiff_subset), ?_⟩, ?_⟩
  · rw [card_union_of_disjoint hdisj, hP_card]
    omega
  · intro x hx
    have hxR : x ∈ R := (mem_sdiff.mp hx).1
    have hfx : f x ∈ R.image f := mem_image_of_mem f hxR
    let y : ↥(R.image f) := ⟨f x, hfx⟩
    have haA0 : Classical.choose (mem_image.mp y.2) ∈ A0 :=
      mem_image.mpr ⟨y, mem_attach _ y, rfl⟩
    have hfa : f (Classical.choose (mem_image.mp y.2)) = f x :=
      (Classical.choose_spec (mem_image.mp y.2)).2
    exact mem_image.mpr ⟨_, mem_union_left P haA0, hfa⟩

private lemma card_fiber_le {α : Type} [DecidableEq α] [Fintype α] {K u : ℕ} (R A : Finset α)
    (hn : #R = 2 * u) (hA : A ∈ R.powersetCard u) :
    #(univ.filter (fun f : α → Fin K => ∀ x ∈ R \ A, f x ∈ A.image f)) ≤
      K ^ (Fintype.card α - u) * u ^ u := by
  rcases mem_powersetCard.mp hA with ⟨hA_sub, hA_card⟩
  let S := univ.filter (fun f : α → Fin K => ∀ x ∈ R \ A, f x ∈ A.image f)
  let T := R \ A
  have hT_card : #T = u := by
    rw [card_sdiff, inter_eq_left.mpr hA_sub, hn, hA_card]
    omega
  let enc : ↥S → (↥(Tᶜ) → Fin K) × (↥T → ↥A) := fun f =>
    (fun x => f.1 x.1,
     fun t =>
       let h := mem_image.mp ((mem_filter.mp f.2).2 t.1 t.2)
       ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
  have hinj : Function.Injective enc := by
    rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ T
    · have h1 := mem_image.mp ((mem_filter.mp hf₁).2 x hx)
      have h2 := mem_image.mp ((mem_filter.mp hf₂).2 x hx)
      have hchoice : Classical.choose h1 = Classical.choose h2 :=
        congrArg Subtype.val (congrFun (congrArg Prod.snd heq) ⟨x, hx⟩)
      have ha1_notT : Classical.choose h1 ∉ T := by
        intro hmem
        exact (mem_sdiff.mp hmem).2 (Classical.choose_spec h1).1
      have hval : f₁ (Classical.choose h1) = f₂ (Classical.choose h1) :=
        congrFun (congrArg Prod.fst heq) ⟨Classical.choose h1, mem_compl.mpr ha1_notT⟩
      calc
        f₁ x = f₁ (Classical.choose h1) := (Classical.choose_spec h1).2.symm
        _ = f₂ (Classical.choose h1) := hval
        _ = f₂ (Classical.choose h2) := by rw [hchoice]
        _ = f₂ x := (Classical.choose_spec h2).2
    · exact congrFun (congrArg Prod.fst heq) ⟨x, mem_compl.mpr hx⟩
  have hcard := Fintype.card_le_of_injective enc hinj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    card_compl, hT_card, hA_card] at hcard
  exact hcard

theorem tail {α : Type} [DecidableEq α] [Fintype α] {K u : ℕ} (R : Finset α)
    (hn : #R = 2 * u) (hK : 64 * u ≤ K) (hk : 0 < K) :
    2 ^ (4 * u) * #(univ.filter (fun f : α → Fin K => #(R.image f) ≤ u)) ≤
      K ^ (Fintype.card α) := by
  have _ := hk
  rcases eq_or_ne u 0 with rfl | _hu
  · simp only [Nat.mul_zero, pow_zero, one_mul]
    calc
      #(univ.filter (fun f : α → Fin K => #(R.image f) ≤ 0))
          ≤ #(univ : Finset (α → Fin K)) := card_le_card (filter_subset _ _)
      _ = K ^ (Fintype.card α) := by simp
  let S := univ.filter (fun f : α → Fin K => #(R.image f) ≤ u)
  let F : Finset α → Finset (α → Fin K) := fun A =>
    univ.filter (fun f : α → Fin K => ∀ x ∈ R \ A, f x ∈ A.image f)
  have hsub : S ⊆ (R.powersetCard u).biUnion F := by
    intro f hf
    obtain ⟨A, hA, hrep⟩ := exists_rep_set R hn f (mem_filter.mp hf).2
    exact mem_biUnion.mpr ⟨A, hA, mem_filter.mpr ⟨mem_univ f, hrep⟩⟩
  have hS : #S ≤ 2 ^ (2 * u) * (K ^ (Fintype.card α - u) * u ^ u) := by
    calc
      #S ≤ #((R.powersetCard u).biUnion F) := card_le_card hsub
      _ ≤ ∑ A ∈ R.powersetCard u, #(F A) := card_biUnion_le
      _ ≤ ∑ _A ∈ R.powersetCard u, (K ^ (Fintype.card α - u) * u ^ u) :=
        sum_le_sum fun A hA => card_fiber_le R A hn hA
      _ = #(R.powersetCard u) * (K ^ (Fintype.card α - u) * u ^ u) := by
        rw [sum_const, smul_eq_mul]
      _ ≤ #(R.powerset) * (K ^ (Fintype.card α - u) * u ^ u) :=
        Nat.mul_le_mul_right _ (card_le_card fun _ hB => mem_powerset.mpr (mem_powersetCard.mp hB).1)
      _ = 2 ^ (2 * u) * (K ^ (Fintype.card α - u) * u ^ u) := by
        rw [card_powerset, hn]
  have hu_le : u ≤ Fintype.card α := by
    have hR_le : #R ≤ Fintype.card α := card_le_univ R
    omega
  calc
    2 ^ (4 * u) * #S
        ≤ 2 ^ (4 * u) * (2 ^ (2 * u) * (K ^ (Fintype.card α - u) * u ^ u)) :=
      Nat.mul_le_mul_left _ hS
    _ = (64 * u) ^ u * K ^ (Fintype.card α - u) := by
      have hpow : 2 ^ (4 * u) * 2 ^ (2 * u) = 64 ^ u := by
        rw [← pow_add]
        have h6 : 4 * u + 2 * u = 6 * u := by omega
        rw [h6, pow_mul]
        norm_num
      rw [mul_pow, ← hpow]
      ring
    _ ≤ K ^ u * K ^ (Fintype.card α - u) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK u)
    _ = K ^ (Fintype.card α) := by
      rw [← pow_add, Nat.add_sub_of_le hu_le]

end ImageTail
