import FaceMix

/-! Sparse elimination of a low rank completion on the support of
disjointness. Only the values on one row slice are used. -/
noncomputable section
namespace MatchPrice.Face
open Finset Module
open scoped Classical
variable {F V E : Type} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {a b m r d n : ℕ} [DecidableEq E]

lemma minus_minus {S A : Finset E} (h : A ⊆ S) : S \ (S \ A) = A := by
  ext i
  simp only [mem_sdiff]
  exact ⟨fun e => by by_contra v; exact e.2 ⟨e.1,v⟩,fun e => ⟨h e,fun v => v.2 e⟩⟩

/-- Eliminate the weight all the way to an ordinary subset relation.
On the chosen slice the matrix need only be specified where y ⊆ X. -/
theorem peel {G : Finset E} (u : Slice G m → V) (v : Finset E → V →ₗ[F] F)
    (hr : finrank F V ≤ r)
    (hc : #(small G (m-d)) * r < (#G).choose m)
    (hne : ∀ x y, y ⊆ x.val → v y (u x) ≠ 0)
    (h : Factors (fun (x : Slice G m) y => bit F (y ⊆ x.val) * v y (u x)) a b) :
    ∃ S : Slice G m, Factors (fun (z y : Finset E) => bit F (y ∩ S.val ⊆ z))
      (#(small S.val (d+1)) * (r*a)) b := by
  obtain ⟨c,S,hs,hcan⟩ := cancelling u hr hc
  let t (y : Finset E) := y ∩ S.val
  let f (y : Finset E) (x : Slice G m) := c x * v (t y) (u x)
  let H (y A : Finset E) := upper Subtype.val (f y) A
  have he (y : Finset E) : H y S.val ≠ 0 := by
    unfold H
    rw [upper_slice]
    exact mul_ne_zero hs (hne S _ inter_subset_right)
  have hz (y T : Finset E) (hT : T ⊆ S.val) (hl : #T < m-d) : H y T = 0 := by
    have hmem : T ∈ small G (m-d) := small_mem.mpr ⟨hT.trans (slice_sub S),hl⟩
    rw [← map_zero (v (t y)), ← hcan T hmem]
    unfold H upper
    rw [map_sum]
    apply sum_congr rfl
    intro x _
    split <;> simp [f]
  choose A hA ht hcard hnon hmin using
    (fun y => select (H y) (show t y ⊆ S.val from inter_subset_right) (he y) (hz y))
  let I := ↥(small S.val (d+1))
  let sel (y : Finset E) : I := ⟨S.val \ A y, small_mem.mpr ⟨sdiff_subset, by
    rw [card_sdiff_of_subset (hA y),slice_card]
    have := hcard y
    omega⟩⟩
  let D (i : I) := S.val \ i.val
  have hi (y : Finset E) : D (sel y) = A y := minus_minus (hA y)
  let M (i : I) (z y : Finset E) := ((-1:F)^#(D i \ z))⁻¹ *
    (if t y ⊆ D i then
      ∑ x : Slice G m, if x.val ∩ D i = z ∩ D i then
        bit F (t y ⊆ x.val) * f y x else 0
    else 0) * (H y (D i))⁻¹
  have hm (i : I) : Factors (M i) (r*a) b :=
    (group (s := Subtype.val) (t := t) u (v ∘ t) hr (h.relabel id t) c (D i)).scale
      (fun z => ((-1:F)^#(D i \ z))⁻¹) (fun y => (H y (D i))⁻¹)
  have hh := Factors.byColumn M hm sel
  have hval (z y : Finset E) : M (sel y) z y = bit F (y ∩ S.val ⊆ z) := by
    unfold M
    rw [hi,ite_eq_left (ht y),exact_slice Subtype.val (f y) (A y) (t y) z (ht y) (hmin y)]
    change _ * (_ * H y (A y) * bit F (t y ⊆ z)) * _ = bit F (t y ⊆ z)
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
      one_mul, mul_comm (H y (A y)), mul_assoc, mul_inv_cancel₀ (hnon y), mul_one]
  change Factors _ (Fintype.card ↥(small S.val (d+1)) * (r*a)) b at hh
  simp_rw [hval,Fintype.card_coe] at hh
  exact ⟨S,hh⟩

/-- Convert a subset relation on a named face back to Boolean disjointness. -/
lemma fromSet {S : Finset E} (hs : #S = m)
    (h : Factors (fun (z y : Finset E) => bit F (y ∩ S ⊆ z)) a b) :
    Factors (fun x y : Fin m → Bool => bit F (∀ i, x i = false ∨ y i = false)) a b := by
  let e : Fin m ≃ ↥S := Fintype.equivOfCardEq (by simp [hs])
  let g : Fin m ↪ E := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  let row (x : Fin m → Bool) := (univ.filter fun i => x i = false).map g
  let col (y : Fin m → Bool) := (univ.filter fun i => y i = true).map g
  have he (x y : Fin m → Bool) :
      bit F (col y ∩ S ⊆ row x) = bit F (∀ i, x i = false ∨ y i = false) := by
    apply bit_iff
    constructor
    · intro hb i
      cases hy : y i with
      | false => exact Or.inr rfl
      | true =>
        have hi : g i ∈ col y ∩ S := mem_inter.mpr
          ⟨mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩,(e i).property⟩
        obtain ⟨j,hj,eq⟩ := mem_map.mp (hb hi)
        exact Or.inl (g.injective eq ▸ (mem_filter.mp hj).2)
    · intro hp j hj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp (mem_inter.mp hj).1
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,
        (hp i).resolve_right (by simp [(mem_filter.mp hi).2])⟩,rfl⟩
  simpa only [he] using h.relabel row col

/-- An arbitrary rank-r completion on disjoint pairs can be removed with
row cost r times a short binomial tail and no change to the column degree. -/
theorem remove (u : (Fin n → Bool) → V) (v : (Fin n → Bool) → V →ₗ[F] F)
    (hr : finrank F V ≤ r) (hd : d ≤ m) (hm : m ≤ n)
    (hc : (∑ i ∈ range (m-d), n.choose i) * r < n.choose m)
    (hne : ∀ x y, (∀ i, x i = false ∨ y i = false) → v y (u x) ≠ 0)
    (h : Factors (fun x y => bit F (∀ i, x i = false ∨ y i = false) * v y (u x)) a b) :
    Factors (fun x y : Fin m → Bool => bit F (∀ i, x i = false ∨ y i = false))
      ((∑ i ∈ range (d+1), m.choose i) * (r*a)) b := by
  let G := (univ : Finset (Fin n))
  let row (x : Slice G m) (i : Fin n) := decide (i ∉ x.val)
  let col (y : Finset (Fin n)) (i : Fin n) := decide (i ∈ y)
  have he (x : Slice G m) (y : Finset (Fin n)) :
      (∀ i, row x i = false ∨ col y i = false) ↔ y ⊆ x.val := by
    simp only [row,col,decide_eq_false_iff_not,not_not]
    exact ⟨fun H i hi => (H i).resolve_right (not_not.mpr hi),
      fun H i => or_iff_not_imp_right.mpr fun e => H (not_not.mp e)⟩
  have h' := h.relabel row col
  simp_rw [he] at h'
  have hG : #G = n := by simp [G]
  have hcount : #(small G (m-d)) * r < (#G).choose m := by
    rw [small_card _ (by rw [hG]; omega),hG]
    exact hc
  obtain ⟨S,hS⟩ := peel (u ∘ row) (v ∘ col) hr hcount
    (fun x y hy => hne _ _ ((he x y).mpr hy)) h'
  rw [small_card _ (by rw [slice_card]; omega),slice_card] at hS
  exact fromSet (slice_card S) hS

end MatchPrice.Face
