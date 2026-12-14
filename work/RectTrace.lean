import PortTrace

/-! Trace bounds for any number of heads and any payload width.
Only the bound on inner products is needed from the particular layer. -/
noncomputable section
namespace RectTrace
open Finset PortWord PortMatrix FourierLayer SparseLayer PortAlphabet
open PortTrace (Selector)

variable {N L : ℕ} {H J O : Type} [DecidableEq H] [DecidableEq J] [DecidableEq O]

theorem selector (h : H) (c : Col H J O) :
    Selector (route qproj h c) ∧ Selector (route kproj h c) ∧ Selector (route vproj h c) := by
  rcases c with ⟨k,s⟩
  by_cases e : h = k
  · subst k
    rcases s with j|j|o <;> simp only [route,ite_true,qproj,kproj,vproj]
    · exact ⟨.inr ⟨_,rfl⟩,.inr ⟨_,rfl⟩,.inl rfl⟩
    · exact ⟨.inl rfl,.inl rfl,.inl rfl⟩
    · exact ⟨.inl rfl,.inl rfl,.inr ⟨_,rfl⟩⟩
  · simp only [route,if_neg e]
    exact ⟨.inl rfl,.inl rfl,.inl rfl⟩

omit [DecidableEq H] [DecidableEq J] [DecidableEq O] in
theorem input_mem (hl : 2 ≤ L) (w : Fin N → Family H J O) (hw : ∀ i h, Good L (w i h))
    (i : Fin N) (c : Col H J O) : row (w i) c ∈ words L := by
  rcases c with ⟨h,j|j|o⟩
  · exact of_query hl ((hw i h).1 j)
  · exact of_key hl ((hw i h).2.1 j)
  · exact of_value hl ((hw i h).2.2 o)

variable [Fintype H] [Fintype J] [Fintype O]

theorem matrix (hl : 2 ≤ L) (w : Fin N → Family H J O) (hw : ∀ i h, Good L (w i h))
    (A : H → Col H J O → Col H J O → ℝ) (ha : ∀ h c, Selector (A h c)) :
    TraceWords.MatrixOK (words L) A (row ∘ w) := by
  constructor
  · intro h c u
    rcases ha h c with e|⟨z,e⟩
    · rw [e]; exact PortAlphabet.zero hl
    · rw [e,select]
      split
      · exact one hl
      · exact PortAlphabet.zero hl
  · intro i h c
    rcases ha h c with e|⟨z,e⟩
    · rw [e,project_zero]; exact PortAlphabet.zero hl
    · rw [e,project_select,mul_one]; exact input_mem hl w hw i z

theorem payload (u : Family H J O) (hu : ∀ h, Good L (u h))
    (h : H) (c : Col H J O) : value L (project (row u) (route vproj h c)) := by
  rcases c with ⟨k,s⟩
  by_cases e : h = k
  · subst k
    rcases s with j|j|o <;> simp only [route,ite_true,vproj,project_select,project_zero,mul_one]
    · exact (small_zero L).2.2
    · exact (small_zero L).2.2
    · exact (hu h).2.2 o
  · simp only [route,if_neg e,project_zero]
    exact (small_zero L).2.2

variable [NeZero N]

theorem block_ok (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (a : PosFree.Row (Col H J O) → PosFree.Row (Col H J O))
    (w : Fin N → Family H J O) (hw : ∀ i h, Good L (w i h))
    (hh : ∀ i j h, dot (w i h) (w j h) ∈ words L) :
    TraceWords.BlockOK (words L) (prim L mode) (block a) (row ∘ w) := by
  have hc (i : Fin N) (h : H) (c : Col H J O) :
      PosFree.coord (prim L mode) (block a) (row ∘ w) i h c ∈ words L :=
    PortAlphabet.head mode hl hn _ _ (fun j => (payload (w j) (hw j) h c).2)
  refine ⟨matrix hl w hw _ (fun h c => (selector h c).1),
    matrix hl w hw _ (fun h c => (selector h c).2.1),
    matrix hl w hw _ (fun h c => (selector h c).2.2),?_,hc,?_⟩
  · intro h i j
    rw [Function.comp_apply,Function.comp_apply,score_eq]
    exact hh i j h
  · rintro i ⟨h,s⟩
    rw [raw_eq]
    exact hc i h _

end RectTrace
