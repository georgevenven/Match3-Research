import PortWord

/-! Put rectangular ports into a single shape. Missing ports and
unused coordinates produce zeros. -/
noncomputable section
namespace PortPad
open Finset PortWord FourierLayer
variable {H J O H' J' O' X Y : Type} {N L : ℕ}

structure Layout (H J O H' J' O' : Type) where
  h : H ↪ H'
  j : J ↪ J'
  o : O ↪ O'

def place [Fintype H] [Fintype J] [Fintype O] [Fintype H'] [Fintype J'] [Fintype O']
    (hh : Fintype.card H ≤ Fintype.card H') (hj : Fintype.card J ≤ Fintype.card J')
    (ho : Fintype.card O ≤ Fintype.card O') : Layout H J O H' J' O' :=
  ⟨Classical.choice (Function.Embedding.nonempty_of_card_le hh),
   Classical.choice (Function.Embedding.nonempty_of_card_le hj),
   Classical.choice (Function.Embedding.nonempty_of_card_le ho)⟩

def ext (e : J ↪ J') (v : J → ℝ) : J' → ℝ := Function.extend e v (fun _ => 0)

theorem on_image (e : J ↪ J') (v : J → ℝ) (j : J) : ext e v (e j) = v j :=
  e.injective.extend_apply _ _ _

theorem outside (e : J ↪ J') (v : J → ℝ) (j : J') (hj : j ∉ Set.range e) : ext e v j = 0 :=
  Function.extend_apply' _ _ _ hj

theorem valid (P : ℝ → Prop) (e : J ↪ J') (v : J → ℝ) (h : ∀ j, P (v j)) (h0 : P 0)
    (j : J') : P (ext e v j) := by
  by_cases hj : j ∈ Set.range e
  · obtain ⟨u,rfl⟩ := hj
    rw [on_image]; exact h u
  · rw [outside _ _ _ hj]; exact h0

variable (e : Layout H J O H' J' O')

def lift (p : Port J O) : Port J' O' := ⟨ext e.j p.ask,ext e.j p.key,ext e.o p.send⟩

def pad (s : Family H J O) : Family H' J' O' :=
  Function.extend e.h (fun h => lift e (s h)) (fun _ => blank J' O')

def project (w : Reply H' O') : Reply H O := fun c => w (e.h c.1,e.o c.2)

theorem at_head (s : Family H J O) (h : H) : pad e s (e.h h) = lift e (s h) :=
  e.h.injective.extend_apply _ _ _

theorem good (s : Family H J O) (hs : ∀ h, Good L (s h)) (h : H') : Good L (pad e s h) := by
  by_cases hh : h ∈ Set.range e.h
  · obtain ⟨a,rfl⟩ := hh
    rw [at_head]
    exact ⟨valid _ e.j _ (hs a).1 (small_zero L).1,
      valid _ e.j _ (hs a).2.1 (small_zero L).2.1,
      valid _ e.o _ (hs a).2.2 (small_zero L).2.2⟩
  · rw [pad,Function.extend_apply' _ _ _ hh]; exact blank_good _

variable [Fintype J] [Fintype J']

theorem dot_eq (p q : Port J O) : dot (lift e p) (lift e q) = dot p q := by
  unfold dot lift
  dsimp only
  symm
  refine Fintype.sum_of_injective e.j e.j.injective _ _ (fun i hi => ?_) (fun i => ?_)
  · rw [outside _ _ _ hi,zero_mul]
  · rw [on_image,on_image]

theorem realize (mode : Mode) (L : ℕ) (x : Fin N → Family H J O) (i : Fin N) :
    project e (pass mode L (pad e ∘ x) i) = pass mode L x i := by
  funext ⟨h,o⟩
  simp only [project,pass,Function.comp_apply,at_head,dot_eq]
  have he (j) : (lift e (x j h)).send (e.o o) = (x j h).send o := on_image _ _ _
  simp only [he]

end PortPad
