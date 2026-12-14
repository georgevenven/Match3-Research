import DecisionLine

/-! Diversity alone can force the Boolean answer at every target. -/
noncomputable section
namespace DecisionDense
open Finset
variable {N M : ℕ} [NeZero M]

def flip (t a : ZMod M) := -t - a

theorem overlap (s : Finset (ZMod M)) (t : ZMod M) :
    2 * #s ≤ M + #(s ∩ s.image (flip t)) := by
  have hc : #(s.image (flip t)) = #s :=
    card_image_of_injective _ (fun a b h => by unfold flip at h; exact sub_right_inj.mp h)
  have hg := card_union_add_card_inter s (s.image (flip t))
  have hm := card_le_univ (s ∪ s.image (flip t))
  rw [ZMod.card] at hm
  omega

theorem few (s : Finset (ZMod M)) (t : ZMod M)
    (h : ∀ a ∈ s, flip t a = a) : #s ≤ 2 := by
  let f := fun a : ZMod M => (a.val + a.val) / M
  have he (a) (ha : a ∈ s) : (a.val + a.val) % M = (-t).val := by
    rw [← ZMod.val_add]
    exact congrArg ZMod.val ((sub_eq_iff_eq_add.mp (h a ha)).symm)
  have hi : Set.InjOn f s := by
    intro a ha b hb hq
    have ea := he a ha
    have eb := he b hb
    have ha' := Nat.mod_add_div (a.val + a.val) M
    have hb' := Nat.mod_add_div (b.val + b.val) M
    unfold f at hq
    rw [hq] at ha'
    apply ZMod.val_injective
    omega
  have hs : s.image f ⊆ range 2 := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    rw [mem_range]
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr
    have := a.val_lt
    omega
  simpa [card_image_of_injOn hi] using card_le_card hs

def hit (d : Bool) (x : Fin N → ZMod M) (i : Fin N) :=
  ∃ j k, (d = true → i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧ x i + x j + x k = 0

theorem reuse (x : Fin N → ZMod M) (i : Fin N) (hd : M < 2 * #(univ.image x)) :
    hit false x i := by
  have hc := overlap (univ.image x) (x i)
  obtain ⟨a,ha⟩ := card_pos.mp
    (show 0 < #(univ.image x ∩ (univ.image x).image (flip (x i))) by omega)
  obtain ⟨ha,hb⟩ := mem_inter.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  obtain ⟨b,hb,he⟩ := mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := mem_image.mp hb
  refine ⟨j,k,by simp,?_⟩
  rw [← he,flip]
  ring

theorem strict (x : Fin N → ZMod M) (i : Fin N) (hd : M + 4 < 2 * #(univ.image x)) :
    hit true x i := by
  let s := (univ.image x).erase (x i)
  have he : #s = #(univ.image x) - 1 := card_erase_of_mem (mem_image_of_mem _ (mem_univ _))
  have hc := overlap s (x i)
  have ha : ¬ ∀ a ∈ s ∩ s.image (flip (x i)), flip (x i) a = a := by
    intro h
    have := few _ _ h
    omega
  push Not at ha
  obtain ⟨a,ha,hne⟩ := ha
  obtain ⟨ha,hb⟩ := mem_inter.mp ha
  obtain ⟨haj,hj⟩ := mem_erase.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hj
  obtain ⟨b,hb,hg⟩ := mem_image.mp hb
  obtain ⟨hak,hk⟩ := mem_erase.mp hb
  obtain ⟨k,_,rfl⟩ := mem_image.mp hk
  refine ⟨j,k,fun _ => ⟨fun h => haj (congrArg x h.symm),
    fun h => hak (congrArg x h.symm),fun h => hne (by rw [h]; exact hg.trans (congrArg x h))⟩,?_⟩
  rw [← hg,flip]
  ring

end DecisionDense
