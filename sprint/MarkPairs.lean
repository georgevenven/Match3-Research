import MarkPopular

/-!
# When a query and a worker both mark the required indices

The first theorem applies separately to each party's own realization.
The second and third apply when the same two realized marking relations
are used across the whole set of queries. Changing the input distribution
with the query requires the separate probability argument in paired_cells.md.
-/

noncomputable section
namespace MarkPairs
open Finset MarkPacking MarkPopular
open scoped Classical

variable {I J Q W : Type*} [Fintype I] [Fintype J] [Fintype Q] [Fintype W]
  {a r : ℕ}

/-- Apart from a small set of bit-query pairs, each worker needs only a short list. -/
theorem decompose (E : I → Q → W → Prop) (hr : 1 ≤ r)
    (hQ : Fintype.card Q ≤ 2 * r ^ 2) (hW : Fintype.card W ≤ 4 * r ^ 2)
    (hc : HasCapacity E a) :
    ∃ (bad : Finset (I × Q)) (res : W → Finset I), #bad ≤ 40 * a * r ^ 3 ∧
      (∀ z, #(res z) ≤ 4 * a) ∧
      ∀ i t z, E i t z → (i,t) ∈ bad ∨ i ∈ res z := by
  obtain ⟨U,hU,hz⟩ := exists_popular_cover E hr hQ hc
  refine ⟨infrequentPairs E r ∪ (U ×ˢ univ), fun z => popular E r z \ U, ?_, hz, ?_⟩
  · apply (card_union_le _ _).trans
    rw [card_product, card_univ]
    exact (Nat.add_le_add (infrequent_pairs_le E hr hQ hW hc) (Nat.mul_le_mul hU hQ)).trans
      (by exact le_of_eq (by ring))
  · intro i t z hit
    by_cases hi : i ∈ U
    · exact Or.inl (mem_union_right _ (mem_product.mpr ⟨hi,mem_univ _⟩))
    by_cases hl : workerDeg E i z ≤ r
    · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,z,hit,hl⟩))
    exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (Nat.le_of_not_ge hl)⟩,hi⟩)

def paired (q : I → J → Q) (E : I → Q → W → Prop) (F : J → Q → W → Prop) :
    Finset (I × J) :=
  univ.filter fun x => ∃ z, E x.1 (q x.1 x.2) z ∧ F x.2 (q x.1 x.2) z

/-- No decoding or linearity restrictions on the markings beyond the two capacities. -/
theorem paired_bound (q : I → J → Q)
    (hl : ∀ j, Function.Injective fun i => q i j)
    (hright : ∀ i, Function.Injective (q i))
    (E : I → Q → W → Prop) (F : J → Q → W → Prop)
    (hr : 1 ≤ r) (hQ : Fintype.card Q ≤ 2 * r ^ 2) (hW : Fintype.card W ≤ 4 * r ^ 2)
    (hE : HasCapacity E a) (hF : HasCapacity F a) :
    #(paired q E F) ≤ 80 * a * r ^ 3 + 64 * a ^ 2 * r ^ 2 := by
  obtain ⟨X,A,cX,cA,AX⟩ := decompose E hr hQ hW hE
  obtain ⟨Y,B,cY,cB,BY⟩ := decompose F hr hQ hW hF
  let L := univ.filter fun x : I × J => (x.1,q x.1 x.2) ∈ X
  let R := univ.filter fun x : I × J => (x.2,q x.1 x.2) ∈ Y
  let Z := univ.biUnion fun z => (A z) ×ˢ (B z)
  have cL : #L ≤ #X := by
    refine card_le_card_of_injOn (fun x => (x.1,q x.1 x.2))
      (fun _ hx => (mem_filter.mp hx).2) ?_
    rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    obtain ⟨rfl,hjl⟩ := Prod.mk.inj h
    exact Prod.ext rfl (hright i hjl)
  have cR : #R ≤ #Y := by
    refine card_le_card_of_injOn (fun x => (x.2,q x.1 x.2))
      (fun _ hx => (mem_filter.mp hx).2) ?_
    rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    obtain ⟨rfl,hik⟩ := Prod.mk.inj h
    exact Prod.ext (hl j hik) rfl
  have cZ : #Z ≤ 64 * a ^ 2 * r ^ 2 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _z : W, ((4*a) * (4*a)) := by
        apply sum_le_sum
        intro z _
        rw [card_product]
        exact Nat.mul_le_mul (cA z) (cB z)
      _ = Fintype.card W * ((4*a) * (4*a)) := by simp
      _ ≤ 4*r^2 * ((4*a) * (4*a)) := Nat.mul_le_mul_right _ hW
      _ = _ := by ring
  have hs : paired q E F ⊆ (L ∪ R) ∪ Z := by
    intro x hx
    obtain ⟨z,he,hf⟩ := (mem_filter.mp hx).2
    rcases AX _ _ _ he with h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    rcases BY _ _ _ hf with g | g
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,g⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,mem_univ _,mem_product.mpr ⟨h,g⟩⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add _ cZ
  exact (card_union_le _ _).trans ((Nat.add_le_add (cL.trans cX) (cR.trans cY)).trans
    (le_of_eq (by ring)))

theorem capacity_needed (q : I → J → Q)
    (hl : ∀ j, Function.Injective fun i => q i j)
    (hright : ∀ i, Function.Injective (q i))
    (E : I → Q → W → Prop) (F : J → Q → W → Prop)
    (hr : 1 ≤ r) (hQ : Fintype.card Q ≤ 2 * r ^ 2) (hW : Fintype.card W ≤ 4 * r ^ 2)
    (hE : HasCapacity E a) (hF : HasCapacity F a)
    (h : r ^ 4 ≤ #(paired q E F)) : r ≤ 144 * a := by
  by_cases ha : a ≤ r
  · have ht := h.trans (paired_bound q hl hright E F hr hQ hW hE hF)
    have hu := Nat.mul_le_mul_left (64*a*r^2) ha
    apply Nat.le_of_mul_le_mul_left (c := r^3) _ (Nat.pow_pos (show r > 0 from hr))
    calc
      _ = r ^ 4 := by ring
      _ ≤ _ := ht
      _ = 80*a*r^3 + (64*a*r^2)*a := by ring
      _ ≤ 80*a*r^3 + (64*a*r^2)*r := Nat.add_le_add_left hu _
      _ = _ := by ring
  · omega

end MarkPairs
