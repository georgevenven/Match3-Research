import HalfLine

/-! The target itself and up to two fixed points of the inverse
involution may be present exactly once under the strict convention.
This closes the remaining four units of slack in the alphabet. -/
noncomputable section
namespace StrictTags
open HalfTags Finset DisjointCounts
variable {M D n : ℕ}

structure Room (M D n : ℕ) : Prop where
  base : 2*n + 4 ≤ D
  space : 2*D ≤ M

theorem admitTags (h : Room M D n) : HalfTags.Room (M+1) D n := by
  obtain ⟨_,_⟩ := h
  constructor <;> omega

def token (M D : ℕ) (a b : Bits n) : Option (Option (Place D n)) → ℕ
  | none => M-3
  | some none => D
  | some (some i) => value (M+1) D a b i

theorem sides (h : Room M D n) (a b : Bits n) (i : Place D n) :
    value (M+1) D a b i < D ∨
    M-D < value (M+1) D a b i ∧ value (M+1) D a b i ≤ M-4 := by
  have hl := h.space
  have hh := h.base
  rcases i with i | i | i
  · simp only [value]; omega
  · exact .inl (limits (admitTags h) i (a i)).2
  · simp only [value]
    have := limits (admitTags h) i (!b i)
    omega

theorem valid (h : Room M D n) (a b : Bits n) (i) : token M D a b i < M := by
  obtain ⟨hh,hl⟩ := h
  rcases i with _|(_|i)
  · simp [token]; omega
  · simp [token]; omega
  · simp only [token]
    have := sides ⟨hh,hl⟩ a b i
    omega

theorem inj (h : Room M D n) (a b : Bits n) : Function.Injective (token M D a b) := by
  have hl := h.space
  have hh := h.base
  rintro (_|(_|i)) (_|(_|j)) he <;> try rfl
  all_goals simp only [token] at he
  · omega
  · have := sides h a b j; omega
  · omega
  · have := sides h a b j; omega
  · have := sides h a b i; omega
  · have := sides h a b i; omega
  · rw [injective (admitTags h) a b he]

theorem no (h : Room M D n) (a : Bits n) (i j : Option (Place D n)) (he :
    (token M D a a (some i) : ZMod M) + (token M D a a (some j) : ZMod M) = 0) :
    i = j ∧ token M D a a (some i) ≠ 1 := by
  have hl := h.space
  have hh := h.base
  have hi := valid h a a (some i)
  have hj := valid h a a (some j)
  have hm : token M D a a (some i) + token M D a a (some j) = 0 ∨
      token M D a a (some i) + token M D a a (some j) = M := by
    rw [← Nat.cast_add,ZMod.natCast_eq_zero_iff] at he
    obtain ⟨k,hk⟩ := he
    rcases k with _|_|k
    · left; simpa using hk
    · right; simpa using hk
    · have := Nat.mul_le_mul_left M (show 2 ≤ k+1+1 by omega)
      omega
  rcases hm with hz|hm
  · refine ⟨Option.some.inj (inj h a a (by omega)),by omega⟩
  rcases i with _|i <;> rcases j with _|j <;> simp only [token] at hm ⊢
  · exact ⟨trivial,by omega⟩
  · have := sides h a a j; omega
  · have := sides h a a i; omega
  · exact False.elim (HalfTags.no (admitTags h) a i j (by omega))

theorem yes (h : Room M D n) {a b : Bits n} (he : a ≠ b) :
    ∃ k : Fin n, (value (M+1) D a b (.inr (.inl k)) : ZMod M) +
      (value (M+1) D a b (.inr (.inr k)) : ZMod M) = 0 := by
  obtain ⟨i,hi⟩ := HalfTags.yes (admitTags h) he
  refine ⟨i,?_⟩
  rw [← Nat.cast_add,ZMod.natCast_eq_zero_iff]
  exact dvd_of_eq (by omega)

end StrictTags
