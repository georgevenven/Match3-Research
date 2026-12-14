import OrbitTags
import Anchored
import CountGap

/-! For decision, no fixed background pair may match. In centered
coordinates the background is a short positive interval disjoint
from all tags and their negatives. -/
noncomputable section
namespace DecisionTags
open DisjointCounts OrbitTags Finset
variable {N M D n : ℕ}

structure Room (N M D n : ℕ) : Prop where
  base : 2*n < D
  length : D ≤ N
  space : 2*(D+n+2) < M

theorem large (h : Room N M D n) : 6*n < M := by obtain ⟨_,_,_⟩ := h; omega

def interval (M D n : ℕ) : Finset (ZMod M) :=
  (range (D-2*n)).image fun i => (↑(3*n+3+i : ℕ) : ZMod M)

theorem card (h : Room N M D n) : #(interval M D n) = D-2*n := by
  unfold interval
  refine (card_image_of_injOn ?_).trans (card_range _)
  intro i hi j hj he
  have := h.space
  simp only [coe_range,Set.mem_Iio] at hi hj
  have := (same (M:=M) (v:=3*n+3+i) (w:=3*n+3+j) (by omega) (by omega)).mp he
  omega

theorem no_pair (h : Room N M D n) {a b : ZMod M}
    (ha : a ∈ interval M D n) (hb : b ∈ interval M D n) : a+b ≠ 0 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  simp only [mem_range] at hi hj
  have := h.space
  exact OrbitTags.disjoint (by omega) (by omega)

theorem apart (h : Room N M D n) : Disjoint (interval M D n) (region M n) := by
  apply disjoint_left.mpr
  intro z hz hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have := h.space
  rw [mem_range] at hi
  rcases mem_union.mp hu with e|e
  · obtain ⟨j,hj,he⟩ := mem_image.mp e
    rw [mem_range] at hj
    have := (same (M:=M) (v:=j+1) (w:=3*n+3+i) (by omega) (by omega)).mp he
    omega
  · obtain ⟨w,hw,hz⟩ := mem_image.mp e
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    rw [mem_range] at hj
    exact OrbitTags.disjoint (by omega : 1 ≤ 3*n+3+i) (M:=M)
      (by omega : 3*n+3+i+(j+1)<M) (eq_neg_iff_add_eq_zero.mp hz.symm)

theorem mixed (h : Room N M D n) {a b : ZMod M}
    (ha : a ∈ interval M D n) (hb : b ∈ region M n) : a+b ≠ 0 := by
  intro hz
  exact disjoint_left.mp (apart h) ha ((eq_neg_iff_add_eq_zero.mpr hz).symm ▸ closed _ hb)

abbrev Place (N n : ℕ) := Fin (N-2*n) ⊕ Slot n

def center (M D n : ℕ) {u : ℕ} (j : Fin u) : ZMod M := ↑(3*n+3+j.val%(D-2*n) : ℕ)

def values (M D : ℕ) (a b : Bits n) : Place N n → ZMod M :=
  Sum.elim (center M D n) (val M a b)

theorem inside (h : Room N M D n) (j : Fin (N-2*n)) : center M D n j ∈ interval M D n :=
  mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt j.val (Nat.sub_pos_of_lt h.base)),rfl⟩

theorem image (h : Room N M D n) (a b : Bits n) :
    #(univ.image (values (N:=N) M D a b)) = D := by
  have he : univ.image (values (N:=N) M D a b) =
      interval M D n ∪ univ.image (val M a b) := by
    ext z
    simp only [mem_image,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨j|j,rfl⟩
      · exact .inl (inside h j)
      · exact .inr ⟨j,rfl⟩
    · rintro (hz|⟨j,rfl⟩)
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        have hi' := mem_range.mp hi
        have := h.length
        refine ⟨.inl ⟨i,by omega⟩,?_⟩
        simp [values,center,Nat.mod_eq_of_lt hi']
      · exact ⟨.inr j,rfl⟩
  have hd : Disjoint (interval M D n) (univ.image (val M a b)) :=
    (apart h).mono_right (image_subset_iff.mpr (fun i _ => OrbitTags.inside M a b i))
  rw [he,card_union_of_disjoint hd,card h,card_image_of_injective _ (injective (large h) a b),
    card_univ,Fintype.card_sum,Fintype.card_fin]
  have := h.base
  omega

theorem answer (h : Room N M D n) (a b : Bits n) (i j : Place N n)
    (he : values M D a b i + values M D a b j = 0) : meets a b := by
  rcases i with u|u <;> rcases j with v|v
  · exact False.elim (no_pair h (inside h u) (inside h v) he)
  · exact False.elim (mixed h (inside h u) (OrbitTags.inside _ a b v) he)
  · exact False.elim (mixed h (inside h v) (OrbitTags.inside _ a b u) ((add_comm _ _).trans he))
  · exact (intersects (large h) a b).mp ⟨u,v,he⟩

end DecisionTags
