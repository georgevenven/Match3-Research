import PortAlphabet
import TraceWords

/-! The stored alphabet includes every input and output of a block,
all three matrices, projections, scores and each head before summation. -/
noncomputable section
namespace PortTrace
open Finset PortStage PortWord PortNet PortMatrix PortCompiler FourierLayer SparseLayer
open PortAlphabet

variable {N L B : ℕ} {X Y : Type}

def Selector {I : Type} [DecidableEq I] (a : I → ℝ) : Prop :=
  a = (fun _ => 0) ∨ ∃ z : I, a = select z 1

theorem selector (h : All L) (c : F L B) :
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

theorem input_mem (hl : 2 ≤ L) (w : Fin N → Bus L B) (hw : ∀ i h, Good L (w i h))
    (i : Fin N) (c : F L B) : row (w i) c ∈ words L := by
  rcases c with ⟨h,j|j|o⟩
  · exact of_query hl ((hw i h).1 j)
  · exact of_key hl ((hw i h).2.1 j)
  · exact of_value hl ((hw i h).2.2 o)

theorem matrix (hl : 2 ≤ L) (w : Fin N → Bus L B) (hw : ∀ i h, Good L (w i h))
    (A : All L → F L B → F L B → ℝ) (ha : ∀ h c, Selector (A h c)) :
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

theorem payload (u : Bus L B) (hu : ∀ h, Good L (u h))
    (h : All L) (c : F L B) : value L (project (row u) (route vproj h c)) := by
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

theorem block_ok (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (a : Vector L B → Vector L B)
    (w : Fin N → Bus L B) (hw : ∀ i h, Good L (w i h)) :
    TraceWords.BlockOK (words L) (prim L mode) (block a) (row ∘ w) := by
  have hc (i : Fin N) (h : All L) (c : F L B) :
      PosFree.coord (prim L mode) (block a) (row ∘ w) i h c ∈ words L :=
    PortAlphabet.head mode hl hn _ _ (fun j => (payload (w j) (hw j) h c).2)
  refine ⟨matrix hl w hw _ (fun h c => (selector h c).1),
    matrix hl w hw _ (fun h c => (selector h c).2.1),
    matrix hl w hw _ (fun h c => (selector h c).2.2),?_,hc,?_⟩
  · intro h i j
    rw [Function.comp_apply,Function.comp_apply,score_eq]
    exact partial_dot hl (hw i h) (hw j h) univ
  · rintro i ⟨h,s⟩
    rw [raw_eq]
    exact hc i h _

theorem uses (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (s : Chain L B X Y) (hs : safe s) (x : Fin N → X) :
    TraceWords.Uses (words L) (prim L mode) (blocks s) (input s ∘ x) := by
  induction s with
  | last s =>
    have hw (i : Fin N) := start_safe hs (x i)
    have ha := block_ok mode hl hn id _ hw
    rw [blocks,TraceWords.Uses,TraceWords.Uses]
    exact ⟨input_mem hl _ hw,ha,ha.sum⟩
  | cons s t ih =>
    have hw (i : Fin N) := start_safe hs (x i)
    rw [blocks,TraceWords.Uses,PortCompiler.step]
    exact ⟨input_mem hl _ hw,block_ok mode hl hn _ _ hw,ih hs.2 _⟩

theorem fits (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (s : Chain L B ℕ ℕ) (hs : safe s) (M : ℕ) :
    TraceWords.Fits (words L) (prim L mode) (compile s) N M :=
  fun x _ => uses mode hl hn s hs x

end PortTrace
