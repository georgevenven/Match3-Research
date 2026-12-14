import Diversity

/-! An interval of possible diversities permits a single fixed layout.
For dyadic intervals its capacity is at most twice the pointwise one. -/
noncomputable section
namespace DiversityBand
open Diversity Finset
variable {N M A Z D B : ℕ}

def slots (M A Z : ℕ) := min (uniform Z M) (ratio M A)

theorem slots_le (ha : 0 < A) :
    slots M A Z ≤ B ↔ (Z ≤ B^2 ∨ M ≤ B*(B^2+1)) ∨ M ≤ B*A := by
  rw [slots,min_le_iff,uniform_le,ratio_le ha]

theorem iff_all (ha : 0 < A) (haz : A ≤ Z) :
    (∀ D, A ≤ D → D ≤ Z → D ≤ B^2 ∨ M ≤ B*D) ↔ slots M A Z ≤ B := by
  rw [slots_le ha]
  constructor
  · intro h
    by_cases ht : Z ≤ B^2
    · exact .inl (.inl ht)
    have h' := h (max A (B^2+1)) (le_max_left ..) (max_le haz (by omega))
    rcases h' with he|he
    · omega
    rcases le_total A (B^2+1) with hb|hb
    · rw [max_eq_right hb] at he
      exact .inl (.inr he)
    · rw [max_eq_left hb] at he
      exact .inr he
  · rintro ((h|h)|h) D ha' hz
    · exact .inl (hz.trans h)
    · by_cases ht : D ≤ B^2
      · exact .inl ht
      · exact .inr (h.trans (Nat.mul_le_mul_left _ (by omega)))
    · exact .inr (h.trans (Nat.mul_le_mul_left _ ha'))

theorem point (M : ℕ) (ha : 0 < A) : slots M A A = localSlots M A := by
  apply le_antisymm
  · rw [← iff_all ha le_rfl]
    intro D hd hz
    have he := le_antisymm hd hz
    subst D
    exact (local_le ha).mp le_rfl
  · exact (local_le ha).mpr (((iff_all ha le_rfl).mpr le_rfl) A le_rfl le_rfl)

theorem near (M : ℕ) (ha : 0 < A) (hd : A ≤ D) (hz : D ≤ Z) (hspan : Z ≤ 2*A) :
    localSlots M D ≤ slots M A Z ∧ slots M A Z ≤ 2 * localSlots M D := by
  have hpos := ha.trans_le hd
  refine ⟨(local_le hpos).mpr (((iff_all ha (hd.trans hz)).mpr le_rfl) D hd hz),?_⟩
  rw [slots_le ha]
  rcases (local_le (M:=M) hpos).mp le_rfl with hs|hs
  · left
    left
    rw [mul_pow]
    omega
  · right
    apply hs.trans
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

def dyadic (D : ℕ) := 2^(Nat.log 2 D)

theorem dyadic_range (hd : 0 < D) : 0 < dyadic D ∧ dyadic D ≤ D ∧ D < 2*dyadic D := by
  unfold dyadic
  refine ⟨by positivity,Nat.pow_log_le_self _ hd.ne',?_⟩
  rw [← pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide) D

theorem attainable (hd : 0 < D) (hn : D ≤ N) (hm : D ≤ M) :
    ∃ x : Fin N → ℕ, (∀ i, x i < M) ∧ #(Multiplicity.support x) = D := by
  let x := fun i : Fin N => i.val % D
  have hs : Multiplicity.support x = range D := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ hd)
    · intro hz
      have hv := mem_range.mp hz
      exact mem_image.mpr ⟨⟨z,hv.trans_le hn⟩,mem_univ _,Nat.mod_eq_of_lt hv⟩
  exact ⟨x,fun _ => (Nat.mod_lt _ hd).trans_le hm,by rw [hs,card_range]⟩

theorem iff_inputs (ha : 0 < A) (haz : A ≤ Z) (hn : Z ≤ N) (hm : Z ≤ M) :
    (∀ x : Fin N → ℕ, (∀ i, x i < M) → A ≤ #(Multiplicity.support x) →
      #(Multiplicity.support x) ≤ Z → CubeChain.Fits M B x) ↔ slots M A Z ≤ B := by
  rw [← iff_all ha haz]
  constructor
  · intro h D hD hz
    obtain ⟨x,hx,he⟩ := attainable (ha.trans_le hD) (hz.trans hn) (hz.trans hm)
    have he' := h x hx (by omega) (by omega)
    simpa only [CubeChain.Fits,he] using he'
  · intro h x _ hl hu
    exact h _ hl hu

end DiversityBand
