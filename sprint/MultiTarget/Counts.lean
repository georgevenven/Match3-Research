import BatchTags

/-!
There are n² target addresses, r slots for copies of a single left entry,
r slots for copies of a single right entry, and d filler rows. The total
number of positions does not vary with the multiplicities u and v.
-/
namespace MultiTarget.Counts
open BatchTags MatchPrice.Tags
variable {n d r u v M : ℕ}

abbrev Seats (n r d : ℕ) := Fin r ⊕ (Fin r ⊕ (Edge n ⊕ Fin d))
def goal (r d : ℕ) (z : Edge n) : Seats n r d := .inr (.inr (.inl z))
theorem size : Fintype.card (Seats n r d) = n^2+2*r+d := by
  simp only [Seats,Edge,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

def copies (r d M : ℕ) (a b : Edge n) (u v : ℕ) : Seats n r d → ℕ
 | .inl i => if i.val < u then low a else 20*n^3
 | .inr (.inl j) => if j.val < v then high b else 20*n^3
 | .inr (.inr (.inl z)) => M - want z
 | .inr (.inr (.inr _)) => 20*n^3

def left (a : Edge n) (u : ℕ) : Edge n → Bool := fun x => decide (0 < u ∧ x = a)
def right (b : Edge n) (v : ℕ) : Edge n → Bool := left b v

/-- Collapse repeated witnesses onto the unique active cells. We can use
    index reuse for the reverse direction since the actual witnesses produced
    by the forward direction are in different families. -/
def collapse (a b : Edge n) (u v : ℕ) : Seats n r d → BatchTags.Rows n 1
 | .inl i => if i.val < u then .inl a else .inr (.inr (.inr 0))
 | .inr (.inl j) => if j.val < v then .inr (.inl b) else .inr (.inr (.inr 0))
 | .inr (.inr (.inl z)) => target 1 z
 | .inr (.inr (.inr _)) => .inr (.inr (.inr 0))

lemma collapse_preserves (a b : Edge n) (u v : ℕ) (x : Seats n r d) :
    copies r d M a b u v x = tokens 1 M (left a u) (right b v) (collapse a b u v x) := by
  rcases x with i|j|z|pad
  · by_cases h : i.val < u
    · simp [copies,tokens,collapse,h,left, Nat.zero_lt_of_lt h]
    · simp [copies,tokens,collapse,h]
  · by_cases h : j.val < v
    · simp [copies,tokens,collapse,h,right,left,Nat.zero_lt_of_lt h]
    · simp [copies,tokens,collapse,h]
  · rfl
  · rfl

lemma product_iff (a b z : Edge n) (u v : ℕ) :
    BatchTags.product (left a u) (right b v) z ↔ 0 < u ∧ 0 < v ∧ good a b z := by
  simp only [BatchTags.product,right,left,decide_eq_true_eq,good]
  constructor
  · rintro ⟨k,⟨hu,ha⟩,⟨hv,hb⟩⟩
    rw [← ha,← hb]
    exact ⟨hu,hv,rfl,rfl,rfl⟩
  · rintro ⟨hu,hv,h₁,h₂,h₃⟩
    exact ⟨a.2,⟨hu,Prod.ext h₃ rfl⟩,⟨hv,Prod.ext h₁ h₂.symm⟩⟩

theorem grid (hm : 48*n^3 < M) (a b z : Edge n) (strict : Bool)
    (hu : u ≤ r) (_hv : v ≤ r) :
    Accept M strict (copies r d M a b u v) (goal r d z) ↔ 0 < u ∧ 0 < v ∧ good a b z := by
  constructor
  · rintro ⟨i,j,_,eq⟩
    apply (product_iff a b z u v).mp
    apply (simultaneous (d := 1) hm (left a u) (right b v) z false).mp
    refine ⟨collapse a b u v i,collapse a b u v j,by simp,?_⟩
    rw [← collapse_preserves,← collapse_preserves]
    exact eq
  · rintro ⟨u₀,v₀,h⟩
    let zero : Fin r := ⟨0,by omega⟩
    refine ⟨.inl zero,.inr (.inl zero),by simp [goal],?_⟩
    have hw := want_bounds z
    have he := (match_code a b z).mpr h
    simp only [copies,goal,zero,ite_eq_left u₀,ite_eq_left v₀]
    rw [show M - want z + low a + high b = M by omega, Nat.mod_self]

/-- The n²-address grid is tested at the same quartic modulus as the full problem. -/
theorem quartic (hn : 3 ≤ n) (a b z : Edge n) (strict : Bool)
    (hu : u ≤ r) (hv : v ≤ r) :
    let N := Fintype.card (Seats n r d)
    Accept (N^4) strict (copies r d (N^4) a b u v) (goal r d z) ↔ 0 < u ∧ 0 < v ∧ good a b z := by
  intro N
  apply grid _ a b z strict hu hv
  have hx : n^2 ≤ N := by dsimp only [N]; rw [size]; omega
  have hp : 0 < n^3 := by positivity
  have ht : 49 ≤ n^5 := le_trans (by decide : 49 ≤ 3^5) (Nat.pow_le_pow_left hn _)
  have h₃ := Nat.mul_le_mul_right (n^3) ht
  have h₄ : n^5 * n^3 ≤ N^4 := by
    rw [show n^5 * n^3 = (n^2)^4 by ring]
    exact Nat.pow_le_pow_left hx _
  omega
end MultiTarget.Counts
#print axioms MultiTarget.Counts.quartic
