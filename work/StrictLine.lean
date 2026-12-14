import StrictTags
import DecisionDense

noncomputable section
namespace StrictLine
open StrictTags Finset RealLower DisjointCounts DecisionLower
variable {M D N n H m p : ℕ} [NeZero N]

abbrev Core (D n : ℕ) := Option (Option (HalfTags.Place D n))
abbrev Index (N D n : ℕ) := Core D n ⊕ Fin (N-(D+2))

theorem card (h : Room M D n) : Fintype.card (Core D n) = D+2 := by
  simp only [Core,Fintype.card_option,HalfLine.card (admitTags h)]

def place (h : Room M D n) (hn : D+2 ≤ N) : Fin N ≃ Index N D n :=
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Index N D n) = N by
    simp only [Index,Fintype.card_sum,card h,Fintype.card_fin]; omega)).symm
  e.trans (Equiv.swap (e 0) (.inl none))

theorem first (h : Room M D n) (hn : D+2 ≤ N) :
    place h hn 0 = .inl none := Equiv.swap_apply_left _ _

def collapse (h : Room M D n) : Index N D n → Core D n
  | .inl c => c
  | .inr _ => some (some (HalfLine.special (admitTags h)))

omit [NeZero N] in
theorem pad (h : Room M D n) (a b : Bits n) (k : Fin (N-(D+2))) :
    token M D a b (collapse (N:=N) h (.inr k)) = 1 := rfl

theorem neq (h : Room M D n) (hn : D+2 ≤ N) (i : Fin N) (hi : 0 ≠ i) :
    ∃ z, collapse h (place h hn i) = some z := by
  have he : place h hn i ≠ .inl none :=
    fun e => hi ((place h hn).injective ((first h hn).trans e.symm))
  rcases hv : place h hn i with (_|z)|k
  · exact False.elim (he hv)
  · exact ⟨z,rfl⟩
  · exact ⟨_,rfl⟩

omit [NeZero N] in
theorem unique (h : Room M D n) (a b : Bits n) {i j : Index N D n}
    (he : collapse h i = collapse h j)
    (hx : token M D a b (collapse h i) ≠ 1) : i = j := by
  rcases i with i|i
  · rcases j with j|j
    · exact congrArg Sum.inl he
    · exact False.elim (hx (he ▸ pad h a b j))
  · exact False.elim (hx (pad h a b i))

def entry (M D : ℕ) (a b : Bits n) (i : Core D n) : ZMod M := token M D a b i + (1 : ZMod M)
def line (h : Room M D n) (hn : D+2 ≤ N) (a b : Bits n) :=
  entry M D a b ∘ collapse h ∘ place h hn

theorem target (h : Room M D n) (hn : D+2 ≤ N) (a b : Bits n) :
    line h hn a b 0 = -2 := by
  have hl := h.space
  have hh := h.base
  simp only [line,Function.comp_apply,first,entry,collapse,token]
  rw [Nat.cast_sub (show 3 ≤ M by omega),ZMod.natCast_self]
  push_cast
  ring

theorem promise (h : Room M D n) (hn : D+2 ≤ N) (a b : Bits n) :
    promised (D+2) (-2) (line h hn a b) := by
  have hi : Function.Injective (entry M D a b) := by
    intro i j he
    apply inj h a b
    exact (OrbitTags.same (valid h a b i) (valid h a b j)).mp (add_right_cancel he)
  have hs : Function.Surjective (collapse (N:=N) h) := fun i => ⟨.inl i,rfl⟩
  refine ⟨target h hn a b,?_⟩
  rw [line,← image_image,image_univ_of_surjective (hs.comp (place h hn).surjective),
    card_image_of_injective _ hi,card_univ,card h]

theorem eq (h : Room M D n) (hn : D+2 ≤ N) (a b : Bits n) (i j : Fin N) :
    line h hn a b 0 + line h hn a b i + line h hn a b j =
    (token M D a b (collapse h (place h hn i)) : ZMod M) +
      (token M D a b (collapse h (place h hn j)) : ZMod M) := by
  rw [target]
  simp only [line,Function.comp_apply,entry]
  ring

theorem correct (h : Room M D n) (hn : D+2 ≤ N) (a b : Bits n) :
    DecisionLine.check true (line h hn a b) ↔ a ≠ b := by
  constructor
  · rintro ⟨i,j,hd,he⟩ rfl
    obtain ⟨hi,hj,hij⟩ := hd rfl
    obtain ⟨u,hu⟩ := neq h hn i hi
    obtain ⟨v,hv⟩ := neq h hn j hj
    rw [eq,hu,hv] at he
    obtain ⟨rfl,ht⟩ := no h a u v he
    exact hij ((place h hn).injective (unique h a a (hu.trans hv.symm) (by rw [hu];exact ht)))
  · intro he
    obtain ⟨k,hk⟩ := yes h he
    obtain ⟨i,hi⟩ := (place h hn).surjective (.inl (some (some (.inr (.inl k)))))
    obtain ⟨j,hj⟩ := (place h hn).surjective (.inl (some (some (.inr (.inr k)))))
    refine ⟨i,j,fun _ => ⟨?_,?_,?_⟩,?_⟩
    · intro he; rw [← he,first] at hi; simp at hi
    · intro he; rw [← he,first] at hj; simp at hj
    · intro he; rw [he,hj] at hi; simp at hi
    · rw [eq,hi,hj]
      exact hk

def owner : Core D n → Bool
  | some (some (.inr (.inl _))) => true
  | _ => false

def part (h : Room M D n) (hn : D+2 ≤ N) :=
  univ.filter fun j => owner (collapse h (place h hn j)) = true

def left (h : Room M D n) (hn : D+2 ≤ N) (a : Bits n) := line h hn a (fun _ => false)
def right (h : Room M D n) (hn : D+2 ≤ N) (b : Bits n) := line h hn (fun _ => false) b

theorem split (h : Room M D n) (hn : D+2 ≤ N) (a b : Bits n) :
    assemble (part h hn) (left h hn) (right h hn) a b = line h hn a b := by
  funext j
  simp only [assemble,part,mem_filter,mem_univ,true_and,left,right,line,Function.comp_apply,entry]
  rcases collapse h (place h hn j) with _ | _ | i | i | i <;>
    simp [owner,token,HalfTags.value]

theorem lower (hn : D ≤ N) (hm : 2*D ≤ M+4)
    (A : GridVisible.Layer N H m (ZMod M))
    (hb : ∀ x, promised D (-2) x → GridVisible.fits p A x)
    (hs : ∀ x, promised D (-2) x → (0 < A.out (GridVisible.result A x) ↔ DecisionLine.check true x)) :
    D ≤ 4*H*(m+1)*(p+Nat.clog 2 N+2)+7 := by
  by_cases hd : 6 ≤ D
  · let n := (D-6)/2
    have h : Room M (D-2) n := ⟨by dsimp [n]; omega,by omega⟩
    have h' : D-2+2 ≤ N := by omega
    have he : n ≤ 2*H*(m+1)*(p+Nat.clog 2 N+2) := by
      rw [← show D-2+2 = D by omega] at hb hs
      apply GridVisible.diagonal (part h h') (left h h') (right h h') A (fun y => 0 < y)
        _ (fun a b => a ≠ b) (fun _ => not_not.mpr rfl) (fun _ _ ha _ => not_not.mp ha)
      · intro a b
        rw [split]
        exact (hs _ (promise h h' a b)).trans (correct h h' a b)
      · intro a b
        rw [split]
        exact hb _ (promise h h' a b)
    rw [show 4*H*(m+1)*(p+Nat.clog 2 N+2) = 2*(2*H*(m+1)*(p+Nat.clog 2 N+2)) by ring]
    dsimp [n] at he
    omega
  · omega

end StrictLine
