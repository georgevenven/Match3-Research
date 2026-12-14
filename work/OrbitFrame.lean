import OrbitTags
import HistogramGap

/-! Choose a background disjoint from all tags if many symbols are
missing. If there are many duplicate positions, use one background
copy of every tag instead. -/
noncomputable section
namespace OrbitFrame
open Finset DisjointCounts OrbitTags
variable {M n N D : ℕ}

structure Frame (N M D n : ℕ) where
  fixed : Finset (ZMod M)
  zeros : ℕ
  offset : ℕ
  room : 6*n < M
  target : 0 ∈ fixed
  length : #fixed + zeros + 2*n = N
  distinct : ∀ a b : Bits n, #(fixed ∪ univ.image (val M a b)) = D
  common : ∀ z ∈ region M n, (if z ∈ fixed then 1 else 0) = offset

theorem empty_side [NeZero M] (hn : D ≤ N) (hd : 6*n+1 ≤ D) (hm : D+4*n ≤ M) :
    Nonempty (Frame N M D n) := by
  have hr : 6*n < M := by omega
  have hz : ({0} : Finset (ZMod M)) ⊆ (region M n)ᶜ :=
    singleton_subset_iff.mpr (mem_compl.mpr (outside hr))
  have ht : D-2*n ≤ #(region M n)ᶜ := by
    rw [card_compl,ZMod.card]
    have := small M n
    omega
  obtain ⟨s,hs,hs',he⟩ := exists_subsuperset_card_eq hz (by rw [card_singleton]; omega) ht
  refine ⟨⟨s,N-D,0,hr,singleton_subset_iff.mp hs,by omega,?_,?_⟩⟩
  · intro a b
    have hj : Disjoint s (univ.image (val M a b)) := by
      apply disjoint_left.mpr
      intro z hz hm'
      obtain ⟨j,_,rfl⟩ := mem_image.mp hm'
      exact mem_compl.mp (hs' hz) (inside M a b j)
    rw [card_union_of_disjoint hj,card_image_of_injective _ (injective hr a b),
      card_univ,Fintype.card_sum,Fintype.card_fin]
    omega
  · intro z hz
    exact if_neg (fun h => mem_compl.mp (hs' h) hz)

theorem full_side [NeZero M] (hn : D+2*n ≤ N) (hd : 6*n+1 ≤ D) (hm : D ≤ M) :
    Nonempty (Frame N M D n) := by
  have hr : 6*n < M := by omega
  have hb : #(insert 0 (region M n)) ≤ D := by
    rw [card_insert_of_notMem (outside hr)]
    have := small M n
    omega
  obtain ⟨s,hs,_,he⟩ := exists_subsuperset_card_eq (subset_univ _) hb (by rw [card_univ,ZMod.card]; exact hm)
  refine ⟨⟨s,N-D-2*n,1,hr,hs (mem_insert_self ..),by omega,?_,?_⟩⟩
  · intro a b
    have hj : univ.image (val M a b) ⊆ s := image_subset_iff.mpr fun j _ =>
      hs (mem_insert_of_mem (inside M a b j))
    rwa [union_eq_left.mpr hj]
  · exact fun z hz => if_pos (hs (mem_insert_of_mem hz))

def bits (N M D : ℕ) := (HistogramGap.size N M D - 1) / 6

theorem supply [NeZero M] (hd : 1 ≤ D) (hn : D ≤ N) (hm : D ≤ M) :
    Nonempty (Frame N M D (bits N M D)) := by
  have h : 6*bits N M D + 1 ≤ D := by unfold bits HistogramGap.size; omega
  by_cases ha : D + 4*bits N M D ≤ M
  · exact empty_side hn h ha
  exact full_side (by unfold bits HistogramGap.size at *; omega) h hm

abbrev Base (f : Frame N M D n) := ↥f.fixed ⊕ Fin f.zeros
abbrev Place (f : Frame N M D n) := Base f ⊕ Slot n
def anchor (f : Frame N M D n) : Base f := .inl ⟨0,f.target⟩

def numbering (f : Frame N M D n) : Fin N ≃ Place f :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Place f) = N by
    simp only [Place,Base,Slot,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    have := f.length; omega)).symm

def order [NeZero N] (f : Frame N M D n) : Fin N ≃ Place f :=
  (numbering f).trans (Equiv.swap (numbering f 0) (.inl (anchor f)))

theorem first [NeZero N] (f : Frame N M D n) : order f 0 = .inl (anchor f) :=
  Equiv.swap_apply_left _ _

end OrbitFrame
