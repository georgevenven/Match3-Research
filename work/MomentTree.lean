import MomentSplit
import BlockIndex

/-! An explicit balanced recursion. At leaves the unknown product
of the nonzero sibling factors cancels against a second vector. -/
noncomputable section
namespace MomentTree
open Finset MomentSplit
variable {p : ℕ} [Fact p.Prime]

def lo (s : Finset ℕ) := s.filter (fun a => BlockIndex.rank s a < #s / 2)
def hi (s : Finset ℕ) := s \ lo s

theorem split (s : Finset ℕ) :
    Disjoint (lo s) (hi s) ∧ lo s ∪ hi s = s ∧
    #(lo s) = #s / 2 ∧ #(hi s) = #s - #s / 2 := by
  have inc : lo s ⊆ s := filter_subset _ _
  have size : #(lo s) = #s / 2 := by
    have he : (lo s).image (BlockIndex.rank s) = range (#s / 2) := by
      ext i
      constructor
      · intro h
        obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact mem_range.mpr (mem_filter.mp ha).2
      · intro h
        have hi' := mem_range.mp h
        obtain ⟨a,ha,ha'⟩ := BlockIndex.filled (S := s) (r := i) (by omega)
        exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,by rwa [ha']⟩,ha'⟩
    rw [← card_image_of_injOn (f := BlockIndex.rank s)
      (fun _ ha _ hb => BlockIndex.inj (inc ha) (inc hb)),he,card_range]
  refine ⟨disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha,
    union_sdiff_of_subset inc,size,?_⟩
  rw [hi,card_sdiff_of_subset inc,size]

def solve : ℕ → Finset ℕ → Seq p → Seq p → Seq p
  | 0, _, m, n => fun _ => m 0 / n 0
  | h+1, s, m, n => fun z =>
    if z ∈ lo s then solve h (lo s) (down (hi s) m) (down (hi s) n) z
    else solve h (hi s) (down (lo s) m) (down (lo s) n) z

theorem solve_eq (h : ℕ) (s : Finset ℕ) (m n f w : Seq p)
    (hs : #s ≤ 2^h) (hp : ∀ z ∈ s, z < p)
    (hw : ∀ z ∈ s, w z ≠ 0)
    (hm : Agrees (#s) m (samples s (fun a => f a * w a)))
    (hn : Agrees (#s) n (samples s w))
    (z : ℕ) (hz : z ∈ s) : solve h s m n z = f z := by
  induction h generalizing s m n w with
  | zero =>
    rw [pow_zero] at hs
    have eq : s = {z} := eq_singleton_iff_unique_mem.mpr
      ⟨hz, fun a ha => card_le_one.mp hs a ha z hz⟩
    have ht := card_pos.mpr ⟨z,hz⟩
    rw [solve,hm 0 ht,hn 0 ht,eq]
    simp [samples,hw z hz]
  | succ h ih =>
    rw [pow_succ] at hs
    obtain ⟨hd,he,hlo,hhi⟩ := split s
    have step : ∀ u v : Finset ℕ, Disjoint u v → u ∪ v = s →
        #u ≤ 2^h → z ∈ u → solve h u (down v m) (down v n) z = f z := by
      intro u v hd' he' hu hz'
      subst s
      refine ih u (down v m) (down v n) (fun a => w a * factor p v a) hu
        (fun a ha => hp a (mem_union_left _ ha)) ?_ ?_ (child hd' _ _ hn) hz'
      · intro a ha
        exact mul_ne_zero (hw a (mem_union_left _ ha))
          (nonzero (fun b hb => hp b (mem_union_right _ hb))
            (hp a (mem_union_left _ ha)) (disjoint_left.mp hd' ha))
      · simpa only [mul_assoc] using child hd' _ _ hm
    simp only [solve]
    split_ifs with hx
    · exact step _ _ hd he (by omega) hx
    · exact step _ _ hd.symm ((union_comm _ _).trans he) (by omega)
        (mem_sdiff.mpr ⟨hz,hx⟩)

def decode (h : ℕ) (s : Finset ℕ) (m : Seq p) (z : ℕ) : ZMod p :=
  if z ∈ s then solve h s m (samples s (fun _ => 1)) z else 0

theorem recover (h : ℕ) (s : Finset ℕ) (m f : Seq p)
    (hs : #s ≤ 2^h) (hp : ∀ z ∈ s, z < p)
    (hm : Agrees (#s) m (samples s f)) (z : ℕ) :
    decode h s m z = if z ∈ s then f z else 0 := by
  unfold decode
  split_ifs with hz
  · exact solve_eq h s _ _ f (fun _ => 1) hs hp (by simp)
      (by simpa only [mul_one] using hm) (fun _ _ => rfl) z hz
  · rfl

end MomentTree
