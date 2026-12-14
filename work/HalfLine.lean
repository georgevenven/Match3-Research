import HalfTags

/-! At every diversity up to half the alphabet, one grid layer must
still pay linear cost in D, even for a single Boolean answer. -/
noncomputable section
namespace HalfLine
open HalfTags Finset RealLower DisjointCounts DecisionLower
variable {M D N n H m p : ℕ} [NeZero N]

theorem card (h : Room M D n) : Fintype.card (Place D n) = D := by
  simp only [Place,Fintype.card_sum,Fintype.card_fin]
  have := h.base
  omega

def special (h : Room M D n) : Place D n := .inl ⟨1,by have := h.base; omega⟩

def place (N : ℕ) [NeZero N] (h : Room M D n) (j : Fin N) : Place D n :=
  let u : Fin D := ⟨0,by have := h.base; omega⟩
  let e := (Fintype.equivFinOfCardEq (card h)).symm
  Equiv.swap (e u) (special h) (e ⟨j.val%D,Nat.mod_lt _ (by have := h.base; omega)⟩)

theorem first (h : Room M D n) : place N h 0 = special h := by
  simp [place]

theorem onto (h : Room M D n) (hn : D ≤ N) : Function.Surjective (place N h) := by
  intro y
  let u : Fin D := ⟨0,by have := h.base; omega⟩
  let e := (Fintype.equivFinOfCardEq (card h)).symm
  obtain ⟨j,rfl⟩ := (e.trans (Equiv.swap (e u) (special h))).surjective y
  refine ⟨⟨j.val, j.isLt.trans_le hn⟩,?_⟩
  simp [place,Equiv.trans_apply,u,e,Nat.mod_eq_of_lt j.isLt]

def line (h : Room M D n) (a b : Bits n) (j : Fin N) : ZMod M := value M D a b (place N h j)

theorem target (h : Room M D n) (a b : Bits n) : line (N:=N) h a b 0 = 1 := by
  simp [line,first,special,value]

theorem promise (h : Room M D n) (hn : D ≤ N) (a b : Bits n) :
    promised D 1 (line (N:=N) h a b) := by
  have hi : Function.Injective (fun i => (value M D a b i : ZMod M)) := fun i j he =>
    injective h a b ((OrbitTags.same (valid h a b i) (valid h a b j)).mp he)
  refine ⟨target h a b,?_⟩
  rw [show line (N:=N) h a b = (fun i => (value M D a b i : ZMod M)) ∘ place N h from rfl,
    ← image_image,image_univ_of_surjective (onto h hn),card_image_of_injective _ hi,
    card_univ,card h]

theorem pair {u v : ℕ} (hu : u < M) (hv : v < M) :
    (1 + u + v : ZMod M) = 0 ↔ 1+u+v = M := by
  rw [← Nat.cast_one (R:=ZMod M),← Nat.cast_add,← Nat.cast_add,
    ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨k,hk⟩
    rcases k with _ | _ | k
    · simp at hk
    · simpa using hk
    · have := Nat.mul_le_mul_left M (show 2 ≤ k+1+1 by omega)
      omega
  · intro he; rw [he]

theorem correct (h : Room M D n) (hn : D ≤ N) (a b : Bits n) (d : Bool) :
    DecisionLine.check d (line (N:=N) h a b) ↔ a ≠ b := by
  constructor
  · rintro ⟨i,j,_,he⟩ rfl
    rw [target] at he
    exact no h a _ _ ((pair (valid h a a (place N h i)) (valid h a a (place N h j))).mp he)
  · intro he
    obtain ⟨k,hk⟩ := yes h he
    obtain ⟨i,hi⟩ := onto h hn (.inr (.inl k))
    obtain ⟨j,hj⟩ := onto h hn (.inr (.inr k))
    refine ⟨i,j,fun _ => ⟨?_,?_,?_⟩,?_⟩
    · intro he; rw [← he,first,special] at hi; contradiction
    · intro he; rw [← he,first,special] at hj; contradiction
    · intro he; rw [he,hj] at hi; simp at hi
    · rw [target,line,line,hi,hj]
      exact (pair (valid h _ _ _) (valid h _ _ _)).mpr hk

def part (N : ℕ) [NeZero N] (h : Room M D n) :=
  univ.filter fun j => DecisionLine.owner (place N h j) = true

def left (h : Room M D n) (a : Bits n) := line (N:=N) h a (fun _ => false)
def right (h : Room M D n) (b : Bits n) := line (N:=N) h (fun _ => false) b

theorem split (h : Room M D n) (a b : Bits n) :
    assemble (part N h) (left h) (right h) a b = line h a b := by
  funext j
  simp only [assemble,part,mem_filter,mem_univ,true_and,left,right,line]
  rcases place N h j with i | i | i <;> simp [DecisionLine.owner,value]

theorem lower (hn : D ≤ N) (hm : 2*D ≤ M) (d : Bool)
    (A : GridVisible.Layer N H m (ZMod M))
    (hb : ∀ x, promised D 1 x → GridVisible.fits p A x)
    (hs : ∀ x, promised D 1 x → (0 < A.out (GridVisible.result A x) ↔ DecisionLine.check d x)) :
    D ≤ 4*H*(m+1)*(p+Nat.clog 2 N+2)+3 := by
  by_cases hd : 2 ≤ D
  · let n := (D-2)/2
    have h : Room M D n := ⟨by dsimp [n]; omega,hm⟩
    have he : n ≤ 2*H*(m+1)*(p+Nat.clog 2 N+2) := by
      apply GridVisible.diagonal (part N h) (left h) (right h) A (fun y => 0 < y)
        _ (fun a b => a ≠ b) (fun _ => not_not.mpr rfl) (fun _ _ ha _ => not_not.mp ha)
      · intro a b
        rw [split]
        exact (hs _ (promise h hn a b)).trans (correct h hn a b d)
      · intro a b
        rw [split]
        exact hb _ (promise h hn a b)
    rw [show 4*H*(m+1)*(p+Nat.clog 2 N+2) = 2*(2*H*(m+1)*(p+Nat.clog 2 N+2)) by ring]
    dsimp [n] at he
    omega
  · omega

end HalfLine
