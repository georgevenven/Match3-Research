import DecisionLower

/-! A choice of one symbol from each inverse pair encodes equality,
even at exactly half the alphabet. The fixed target is 1. -/
noncomputable section
namespace HalfTags
open DisjointCounts Finset
variable {M D n : ℕ}

structure Room (M D n : ℕ) : Prop where
  base : 2*n + 2 ≤ D
  space : 2*D ≤ M

abbrev Place (D n : ℕ) := Fin (D-2*n) ⊕ (Fin n ⊕ Fin n)
def tag (D : ℕ) (i : Fin n) (b : Bool) := D - 2*n + 2*i.val + if b then 1 else 0

theorem limits (h : Room M D n) (i : Fin n) (b : Bool) :
    D-2*n ≤ tag D i b ∧ tag D i b < D := by
  have := h.base
  unfold tag
  split <;> omega

theorem same (D : ℕ) (i j : Fin n) (a b : Bool) :
    tag D i a = tag D j b ↔ i = j ∧ a = b := by
  rw [Fin.ext_iff]
  cases a <;> cases b <;> simp [tag] <;> omega

def value (M D : ℕ) (a b : Bits n) : Place D n → ℕ
  | .inl i => i.val
  | .inr (.inl i) => tag D i (a i)
  | .inr (.inr i) => M-1-tag D i (!b i)

theorem valid (h : Room M D n) (a b : Bits n) (i : Place D n) : value M D a b i < M := by
  obtain ⟨h₁,h₂⟩ := h
  rcases i with i | i | i
  · simp only [value]; omega
  · exact (limits ⟨h₁,h₂⟩ _ _).2.trans_le (by omega)
  · simp only [value]; omega

theorem injective (h : Room M D n) (a b : Bits n) : Function.Injective (value M D a b) := by
  have hl := h.space
  have hh := h.base
  rintro (i|i|i) (j|j|j) he
  all_goals simp only [value] at he
  · rw [Fin.ext he]
  · have := limits h j (a j); omega
  · have := limits h j (!b j); omega
  · have := limits h i (a i); omega
  · rw [((same ..).mp he).1]
  · have := limits h i (a i); have := limits h j (!b j); omega
  · have := limits h i (!b i); omega
  · have := limits h i (!b i); have := limits h j (a j); omega
  · have := limits h i (!b i)
    have := limits h j (!b j)
    have e : tag D i (!b i) = tag D j (!b j) := by omega
    rw [((same ..).mp e).1]

theorem no (h : Room M D n) (a : Bits n) (i j : Place D n) :
    1 + value M D a a i + value M D a a j ≠ M := by
  have hl := h.space
  have hh := h.base
  rcases i with i|i|i <;> rcases j with j|j|j <;> simp only [value]
  · omega
  · have := limits h j (a j); omega
  · have := limits h j (!a j); omega
  · have := limits h i (a i); omega
  · have := limits h i (a i); have := limits h j (a j); omega
  · have := limits h i (a i); have := limits h j (!a j)
    intro he
    obtain ⟨rfl,e⟩ := (same D i j (a i) (!a j)).mp (by omega)
    simp at e
  · have := limits h i (!a i); omega
  · have := limits h i (!a i); have := limits h j (a j)
    intro he
    obtain ⟨rfl,e⟩ := (same D i j (!a i) (a j)).mp (by omega)
    simp at e
  · have := limits h i (!a i); have := limits h j (!a j); omega

theorem yes (h : Room M D n) {a b : Bits n} (he : a ≠ b) :
    ∃ i : Fin n, 1 + value M D a b (.inr (.inl i)) + value M D a b (.inr (.inr i)) = M := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  refine ⟨i,?_⟩
  have := h.space
  have := limits h i (a i)
  have e : (!b i) = a i := by cases ha : a i <;> cases hb : b i <;> simp_all
  simp only [value,e]
  omega

end HalfTags
