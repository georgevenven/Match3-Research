import ListCover

/-!
Each left vertex (a source value) belongs to a set of masks. At each
step remove masks too large for the remaining pool. If no right vertex
isolates a given nonempty set, enough light masks hit that set.
-/
noncomputable section
namespace PoolMasks
open Finset ListCover
variable {d K t a h q : ℕ}

def part (F : Family d K) (S : Finset (Fin d)) (y : Fin K) :=
  S.filter fun v => y ∈ F v

def lit (F : Family d K) (S : Finset (Fin d)) := S.biUnion F

theorem lit_iff {F : Family d K} {S : Finset (Fin d)} {y : Fin K} :
    y ∈ lit F S ↔ (part F S y).Nonempty := by
  simp [lit,part,Finset.Nonempty]

def Multiple (F : Family d K) (S : Finset (Fin d)) : Prop :=
  S.Nonempty ∧ ∀ y, #(part F S y) ≠ 1

def heavy (F : Family d K) (a t : ℕ) (U : Finset (Fin d)) :=
  univ.filter fun y => #U < (2*t*a)*#(part F U y)

def thin (F : Family d K) (a t : ℕ) (U : Finset (Fin d)) (C : Finset (Fin K)) :=
  (C \ heavy F a t U).biUnion (part F U)

def Valid (F P : Family d K) (a t : ℕ) : Prop :=
  (∀ v, #(P v) ≤ t) ∧ ∀ U (R : Finset (Fin d)) (Y : Family d K),
    (∀ i ∈ R, ∃ S, Multiple F S ∧ Y i = lit F S \ heavy F a t U) →
    ∀ i ∈ R, ∃ j ∈ cover P Y R, j ∈ Y i

theorem shrink {F : Family d K} {U : Finset (Fin d)} {C : Finset (Fin K)}
    (hc : #C ≤ 2*t) (ht : 0 < t) : a * #(thin F a t U C) ≤ #U := by
  let W := C \ heavy F a t U
  have light (y) (hy : y ∈ W) : 2*t*a*#(part F U y) ≤ #U :=
    Nat.le_of_not_gt fun e => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hw : #W ≤ 2*t := (card_le_card sdiff_subset).trans hc
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
  calc
    _ = 2*t*a*#(W.biUnion (part F U)) := by rw [←mul_assoc (2*t) a]; rfl
    _ ≤ 2*t*a*∑ y ∈ W, #(part F U y) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ y ∈ W, (2*t*a)*#(part F U y) := mul_sum _ _ _
    _ ≤ ∑ _ ∈ W, #U := sum_le_sum light
    _ = #W * #U := by simp
    _ ≤ 2*t * #U := Nat.mul_le_mul_right _ hw

theorem subset {F : Family d K} {a t : ℕ} {U : Finset (Fin d)} {C : Finset (Fin K)} :
    thin F a t U C ⊆ U := by
  intro v hv
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
  exact (mem_filter.mp hj).1

lemma incident (F : Family d K) (S : Finset (Fin d)) (hF : ∀ v, #(F v) ≤ h) :
    ∑ y, #(part F S y) ≤ h * #S := by
  unfold part
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _v ∈ S, h := by
      apply sum_le_sum
      intro v _
      rw [←card_filter, filter_mem_eq_inter, univ_inter]
      exact hF v
    _ = _ := by simp [mul_comm]

lemma few_heavy {F : Family d K} (hF : ∀ v, #(F v) ≤ h)
    (U : Finset (Fin d)) (a t : ℕ) : #(heavy F a t U) ≤ 2*t*a*h := by
  by_cases hu : U.Nonempty
  · apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hu)
    let A := heavy F a t U
    calc
      _ = ∑ _ ∈ A, #U := by simp [A]
      _ ≤ ∑ y ∈ A, 2*t*a*#(part F U y) :=
        sum_le_sum fun _ hy => (mem_filter.mp hy).2.le
      _ ≤ ∑ y, 2*t*a*#(part F U y) := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := by
        rw [←mul_sum,mul_assoc (2*t*a)]
        exact Nat.mul_le_mul_left _ (incident _ _ hF)
  · simp [not_nonempty_iff_eq_empty.mp hu,heavy,part]

def Expands (F : Family d K) (h q : ℕ) : Prop :=
  ∀ S : Finset (Fin d), S.Nonempty → #S ≤ q → h*#S < 2*#(lit F S)

lemma tiny {F : Family d K} {S : Finset (Fin d)} (hF : ∀ v, #(F v) ≤ h)
    (he : Expands F h q) (hs : Multiple F S) : q < #S := by
  have size : 2*#(lit F S) ≤ h*#S := by
    calc
      _ = ∑ _ ∈ lit F S, 2 := by simp [mul_comm]
      _ ≤ ∑ y ∈ lit F S, #(part F S y) := by
        apply sum_le_sum
        intro y hy
        have := card_pos.mpr <| lit_iff.mp hy
        have := hs.2 y
        omega
      _ ≤ ∑ y, #(part F S y) := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := incident _ _ hF
  exact Nat.lt_of_not_ge fun e => (he S hs.1 e).not_ge size

theorem dense {F : Family d K} {S : Finset (Fin d)} (hF : ∀ v, #(F v) ≤ h)
    (he : Expands F h q) (hs : Multiple F S) (hq : 0 < q) :
    h*q < 2*#(lit F S) := by
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (tiny hF he hs).le
  have non : T.Nonempty := card_pos.mp (ht.symm ▸ hq)
  have sub : lit F T ⊆ lit F S := by
    intro y hy
    obtain ⟨v,hv,h⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨v,hT hv,h⟩
  have e := he T non ht.le
  rw [ht] at e
  exact e.trans_le (Nat.mul_le_mul_left _ (card_le_card sub))

theorem valid {F P : Family d K} (hF : ∀ v, #(F v) ≤ h)
    (he : Expands F h q) (hp : Hitter P t) (hq : 0 < q)
    (eq : q = 8*a*t) (hk : K = 64*h*q) :
    Valid F P a t := by
  refine ⟨hp.2.1,?_⟩
  intro U R Y hf
  apply hits hp
  intro i hi
  obtain ⟨S,hs,hy⟩ := hf i hi
  have e := dense hF he hs hq
  have few := few_heavy hF U a t
  have h1 : h*q=4*(2*t*a*h) := by rw [eq]; ring
  have h2 : K=64*(h*q) := by rw [hk]; ring
  have h3 := card_sdiff_add_card_inter (lit F S) (heavy F a t U)
  have h4 := card_le_card (inter_subset_right (s₁:=lit F S) (s₂:=heavy F a t U))
  rw [hy]
  omega

theorem trivial (d a t : ℕ) :
    Valid (fun v : Fin d => {v}) (fun _ => ∅) a t := by
  refine ⟨by simp,?_⟩
  intro U R Y hf i hi
  obtain ⟨S,⟨⟨v,hv⟩,hm⟩,_⟩ := hf i hi
  exfalso
  apply hm v
  have he : part (fun u : Fin d => {u}) S v = {v} := by
    ext w
    simp [part,Eq.comm]
    aesop
  simp [he]

end PoolMasks
