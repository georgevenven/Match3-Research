import PoolMasks
import ReadBits

/-!
Simultaneous search with a common adaptive mask. The answers are just
Boolean intersections. The computation is uniform across rows: the global
choices use only column populations and the counts from ListCover.pick.
-/
noncomputable section
namespace PoolStep
open Finset ListCover PoolMasks ReadBits
open scoped Classical

abbrev Oracle (d : ℕ) := (Fin d → Bool) → Fin d → Prop
abbrev Relation (d : ℕ) := Fin d → Finset (Fin d)
abbrev Replies (d K D : ℕ) := Fin d → Fin K → Bits D

variable {d K D a t : ℕ} {F P : Family d K} {S : Relation d}
  {x : Fin d → ℕ} {U : Finset (Fin d)} {O : Oracle d}

def Correct (S : Relation d) (O : Oracle d) :=
  ∀ f i, O f i ↔ ∃ v ∈ S i, f v = true

def ask (F : Family d K) (x : Fin d → ℕ) (U : Finset (Fin d)) (y : Fin K)
    (j : Fin D) (b : Bool) (v : Fin d) :=
  decide (v ∈ U ∧ y ∈ F v ∧ (x v).testBit j.val = b)

def batch (O : Oracle d) (F : Family d K) (x : Fin d → ℕ) (D : ℕ) (U : Finset (Fin d)) :
    Replies d K D := fun i y j b => O (ask F x U y j b) i

def occupied (w : Replies d K D) (i : Fin d) :=
  univ.filter fun y => ∃ j b, w i y j b

def winners (w : Replies d K D) (i : Fin d) :=
  univ.filter fun y => read (w i y) ≠ none

def now (w : Replies d K D) (i : Fin d) : Option ℕ :=
  if h : (winners w i).Nonempty then read (w i ((winners w i).min' h)) else none

def live (w : Replies d K D) :=
  univ.filter fun i => (occupied w i).Nonempty ∧ now w i = none

def nextPool (F P : Family d K) (a t : ℕ) (U : Finset (Fin d)) (w : Replies d K D) :=
  let Y := fun i => occupied w i \ heavy F a t U
  thin F a t U (cover P Y (live w))

theorem eq_bits (ho : Correct S O) (i : Fin d) (y : Fin K) :
    batch O F x D U i y = answers ((part F (S i ∩ U) y).image x) D := by
  funext j b
  apply propext
  rw [batch,ho]
  simp only [ask,decide_eq_true_eq,answers,mem_image,part,mem_filter,mem_inter]
  constructor
  · rintro ⟨v,hv,hu,hy,e⟩
    exact ⟨x v,⟨v,⟨⟨hv,hu⟩,hy⟩,rfl⟩,e⟩
  · rintro ⟨_,⟨v,⟨⟨hv,hu⟩,hy⟩,rfl⟩,e⟩
    exact ⟨v,hv,hu,hy,e⟩

theorem occupancy (ho : Correct S O) (hD : 0 < D) (i : Fin d) :
    occupied (batch O F x D U) i = lit F (S i ∩ U) := by
  ext y
  rw [occupied,mem_filter, lit_iff]
  simp only [mem_univ,true_and,eq_bits ho]
  constructor
  · rintro ⟨j,b,z,hz,_⟩
    obtain ⟨v,hv,_⟩ := mem_image.mp hz
    exact ⟨v,hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨⟨0,hD⟩,_,x v,mem_image_of_mem _ hv,rfl⟩

theorem found {w : Replies d K D} {i : Fin d} {v : ℕ} (e : now w i = some v) :
    ∃ y, read (w i y) = some v := by
  unfold now at e
  split at e
  · exact ⟨_,e⟩
  · contradiction

theorem empty {w : Replies d K D} {i : Fin d} (e : now w i = none) (y : Fin K) :
    read (w i y) = none := by
  by_contra hn
  have hy : (winners w i).Nonempty := ⟨y,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  rw [now,dif_pos hy] at e
  exact (mem_filter.mp (min'_mem _ hy)).2 e

def Words (x : Fin d → ℕ) (D : ℕ) := ∀ i, x i < 2^D

theorem single (ho : Correct S O) (hD : 0 < D) (hx : Words x D)
    {i : Fin d} {y : Fin K} {v : ℕ} :
    read (batch O F x D U i y) = some v ↔
      (part F (S i ∩ U) y).image x = {v} := by
  rw [eq_bits ho]
  apply read_iff hD
  intro z hz
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  exact hx j

theorem sound (ho : Correct S O) (hD : 0 < D) (hx : Words x D)
    {i : Fin d} {v : ℕ} (e : now (batch O F x D U) i = some v) :
    v ∈ (S i ∩ U).image x := by
  obtain ⟨y,hy⟩ := found e
  have h := (single ho hD hx).mp hy
  have hv : v ∈ (part F (S i ∩ U) y).image x := by simp [h]
  obtain ⟨j,hj,hv'⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨j,(mem_filter.mp hj).1,hv'⟩

theorem unresolved (ho : Correct S O) (hD : 0 < D) (hx : Words x D)
    {i : Fin d} (e : now (batch O F x D U) i = none) :
    ∀ y, #(part F (S i ∩ U) y) ≠ 1 := by
  intro y hy
  obtain ⟨v,hv⟩ := card_eq_one.mp hy
  have eg : read (batch O F x D U i y) = some (x v) :=
    (single ho hD hx).mpr (by simp [hv])
  rw [empty e] at eg
  contradiction

def Good (F P : Family d K) (a t : ℕ) :=
  Valid F P a t ∧ (∀ v, (F v).Nonempty) ∧ ∀ T, Multiple F T → a < #T

theorem survive (ho : Correct S O) (hD : 0 < D) (hx : Words x D) (hp : Good F P a t)
    {i : Fin d} (hi : (S i ∩ U).Nonempty) (e : now (batch O F x D U) i = none) :
    (S i ∩ nextPool F P a t U (batch O F x D U)).Nonempty := by
  let w := batch O F x D U
  let Y := fun j => occupied w j \ heavy F a t U
  have occ (j) : occupied w j = lit F (S j ∩ U) := occupancy ho hD j
  have hR : ∀ j ∈ live w, ∃ T, Multiple F T ∧ Y j = lit F T \ heavy F a t U := by
    intro j hj
    obtain ⟨_,hn,he⟩ := mem_filter.mp hj
    rw [occ] at hn
    obtain ⟨y,hy⟩ := hn
    obtain ⟨v,hv,_⟩ := mem_biUnion.mp hy
    exact ⟨_,⟨⟨v,hv⟩,unresolved ho hD hx he⟩,by simp only [Y,occ]⟩
  have ilive : i ∈ live w := by
    refine mem_filter.mpr ⟨mem_univ _,?_,e⟩
    rw [occ]
    obtain ⟨v,hv⟩ := hi
    obtain ⟨y,hy⟩ := hp.2.1 v
    exact ⟨y,mem_biUnion.mpr ⟨v,hv,hy⟩⟩
  obtain ⟨y,hy,hy'⟩ := hp.1.2 U (live w) Y hR i ilive
  obtain ⟨hocc,hl⟩ := mem_sdiff.mp hy'
  rw [occ] at hocc
  obtain ⟨v,hv,hF⟩ := mem_biUnion.mp hocc
  obtain ⟨hs,hu⟩ := mem_inter.mp hv
  exact ⟨v,mem_inter.mpr ⟨hs,mem_biUnion.mpr
    ⟨y,mem_sdiff.mpr ⟨hy,hl⟩,mem_filter.mpr ⟨hu,hF⟩⟩⟩⟩

end PoolStep
