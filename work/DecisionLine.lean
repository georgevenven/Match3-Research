import DecisionTags

/-! Translation changes the prescribed token to twice the shift.
A zero triple then means that the two centered tags are inverses. -/
noncomputable section
namespace DecisionLine
open DecisionTags Finset RealLower DisjointCounts
variable {N M D n : ℕ} [NeZero N]

def zero (h : Room N M D n) : Fin (N-2*n) := ⟨0,by obtain ⟨_,_,_⟩ := h; omega⟩

def ord (h : Room N M D n) : Fin N ≃ Place N n :=
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Place N n) = N by
    simp only [Place,OrbitTags.Slot,Fintype.card_sum,Fintype.card_fin]
    obtain ⟨_,_,_⟩ := h; omega)).symm
  e.trans (Equiv.swap (e 0) (.inl (zero h)))

theorem first (h : Room N M D n) : ord h 0 = .inl (zero h) := Equiv.swap_apply_left _ _

def shift (M n : ℕ) : ZMod M := (n:ZMod M)+1

def line (h : Room N M D n) (a b : Bits n) (i : Fin N) :=
  values M D a b (ord h i) - shift M n

theorem target (h : Room N M D n) (a b : Bits n) : line h a b 0 = 2*shift M n := by
  rw [line,first]
  simp [values,zero,center,shift]
  ring

theorem condition (h : Room N M D n) (a b : Bits n) (i j : Fin N) :
    line h a b 0 + line h a b i + line h a b j =
      values M D a b (ord h i) + values M D a b (ord h j) := by
  rw [target,line,line]
  ring

def owner : Place N n → Bool
  | .inr (.inl _) => true
  | _ => false

def part (h : Room N M D n) := univ.filter fun j => owner (ord h j) = true
def left (h : Room N M D n) (a : Bits n) := line h a (fun _ => false)
def right (h : Room N M D n) (b : Bits n) := line h (fun _ => false) b

theorem split (h : Room N M D n) (a b : Bits n) :
    assemble (part h) (left h) (right h) a b = line h a b := by
  funext j
  simp only [assemble,part,mem_filter,mem_univ,true_and,left,right,line]
  rcases ord h j with k | (k|k) <;> simp [owner] <;> rfl

theorem diversity (h : Room N M D n) (a b : Bits n) : #(univ.image (line h a b)) = D := by
  change #(univ.image ((fun z => z - shift M n) ∘ (values M D a b ∘ ord h))) = D
  rw [← image_image,card_image_of_injective _ (fun _ _ he => sub_left_inj.mp he),
    ← image_image,image_univ_of_surjective (ord h).surjective]
  exact DecisionTags.image h _ _

def check (d : Bool) (x : Fin N → ZMod M) :=
  ∃ i j, (d = true → 0 ≠ i ∧ 0 ≠ j ∧ i ≠ j) ∧ x 0 + x i + x j = 0

theorem correct (h : Room N M D n) (d : Bool) (a b : Bits n) :
    check d (line h a b) ↔ meets a b := by
  constructor
  · rintro ⟨i,j,_,he⟩
    rw [condition] at he
    exact DecisionTags.answer h a b _ _ he
  · rintro ⟨i,ha,hb⟩
    let j := (ord h).symm (.inr (.inl i))
    let k := (ord h).symm (.inr (.inr i))
    have hj : ord h j = .inr (.inl i) := Equiv.apply_symm_apply _ _
    have hk : ord h k = .inr (.inr i) := Equiv.apply_symm_apply _ _
    refine ⟨j,k,fun _ => ⟨?_,?_,?_⟩,?_⟩
    · intro e
      have := congrArg (ord h) e
      simp [first,hj] at this
    · intro e
      have := congrArg (ord h) e
      simp [first,hk] at this
    · intro e
      have := congrArg (ord h) e
      simp [hj,hk] at this
    rw [condition,hj,hk]
    exact (OrbitTags.mixed (large h) a b i i).mpr ⟨rfl,ha,hb⟩

end DecisionLine
