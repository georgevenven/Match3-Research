import PrefixSums

/-! A promise-free test for the conditional support bound. All the
moments are computed in parallel. Earlier, coarser levels rule out
unsound sparse decodings of a dense final histogram. -/
noncomputable section
namespace PrefixCheck
open PrefixSums SparseMoments Finset

def cap (S : ℕ) := 6*S+1

abbrev Reply (p S H : ℕ) := Fin (H+1) → Fin (2 * cap S) → ZMod p

def width (p S : ℕ) (m : Fin (2 * cap S) → ZMod p) :=
  #((range p).filter fun z => decode p (cap S) m z ≠ 0)

def accept (p S H : ℕ) (m : Reply p S H) : Prop :=
  (∀ h, width p S (m h) ≤ 2*S) ∧ width p S (m 0) ≤ S

variable {A : Type} {p S H : ℕ} [Fact p.Prime] (D : Finset A) (f g : A → ℕ)

def measure (p S H : ℕ) (D : Finset A) (f g : A → ℕ) : Reply p S H :=
  fun h => data p (cap S) D (atBit f g h.val)

theorem width_eq (hd : #D < p) (hy : ∀ a ∈ D, f a + g a < p)
    (h : ℕ) (hs : #(support D f g h) ≤ cap S) :
    width p S (data p (cap S) D (atBit f g h)) = #(support D f g h) := by
  have hv (a : A) (ha : a ∈ D) : atBit f g h a < p :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.div_le_self _ _) (Nat.div_le_self _ _)) (hy a ha)
  unfold width
  congr 1
  ext z
  by_cases hz : z < p
  · rw [mem_filter,mem_range,and_iff_right hz, SparseMoments.recover D _ hd hv hs z hz]
    simp only [support,mem_image,← Nat.pos_iff_ne_zero,
      sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    refine exists_congr (fun a => and_congr_right (fun _ => ?_))
    by_cases h0 : atBit f g h a = z <;> simp [h0]
  · have hnot : z ∉ support D f g h := by
      intro he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact hz (hv a ha)
    simp [hz,hnot]

theorem exact (hd : #D < p) (hy : ∀ a ∈ D, f a + g a < p)
    (hf : ∀ a ∈ D, f a < 2^H) (hg : ∀ a ∈ D, g a < 2^H) :
    accept p S H (measure p S H D f g) ↔ #(support D f g 0) ≤ S := by
  let m := measure p S H D f g
  have eq (h : Fin (H+1)) (hh : #(support D f g h.val) ≤ cap S) :
      width p S (m h) = #(support D f g h.val) := width_eq D f g hd hy _ hh
  constructor
  · intro ha
    have aux (u : ℕ) (hu : u ≤ H) :
        #(support D f g (H-u)) ≤ cap S := by
      induction u with
      | zero =>
        simpa only [Nat.sub_zero] using
          (base D f g hf hg).trans (show 1 ≤ cap S by unfold cap; omega)
      | succ u ih =>
        have hw := ha.1 ⟨H-u,by omega⟩
        change width p S (m ⟨H-u,by omega⟩) ≤ 2*S at hw
        rw [eq ⟨H-u,by omega⟩ (ih (by omega))] at hw
        change #(support D f g (H-u)) ≤ 2*S at hw
        have he := PrefixSums.refine D f g (H-(u+1))
        rw [show H-(u+1)+1 = H-u by omega] at he
        exact he.trans (by unfold cap; omega)
    have hs : #(support D f g 0) ≤ cap S := by simpa using aux H le_rfl
    exact (eq 0 hs).symm.le.trans ha.2
  · intro hb
    have cs (h : Fin (H+1)) : #(support D f g h.val) ≤ 2*S :=
      (coarse D f g h.val).trans (Nat.mul_le_mul_left _ hb)
    have ee (h : Fin (H+1)) := eq h ((cs h).trans (by unfold cap; omega))
    exact ⟨fun h => (ee h).le.trans (cs h),(ee 0).le.trans hb⟩

end PrefixCheck
