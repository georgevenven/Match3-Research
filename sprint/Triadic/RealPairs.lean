import RatioProtocol

/-!
One exact normalized read per coordinate at one public receiver.
The mask, real numerator, denominator and quantizer may all vary by coordinate.
The two varying input blocks may be anywhere as long as no allowed pair crosses.
No assumption on norms, temperatures, gaps, or the final decision rule.
-/
noncomputable section
namespace Triadic.RealPairs
open DisjointCounts Finset
variable {N k p w : ℕ} {I T : Type} [Fintype I]

/-- A site depends on Alice alone, or on Bob alone, respectively. -/
def FromA (x : Bits k → Bits k → Fin N → T) (j : Fin N) :=
  ∀ a b b', x a b j = x a b' j

def FromB (x : Bits k → Bits k → Fin N → T) (j : Fin N) :=
  ∀ a a' b, x a b j = x a' b j

/-- Both sites of a pair must be readable by one of the parties.
Public sites are readable by both. -/
def Separate (x : Bits k → Bits k → Fin N → T) (E : Finset (Fin N × Fin N)) :=
  ∀ e ∈ E, (FromA x e.1 ∧ FromA x e.2) ∨ (FromB x e.1 ∧ FromB x e.2)

/-- A geometric gap suffices, regardless of positional encodings. -/
theorem gap_separates {x : Bits k → Bits k → Fin N → T} {E : Finset (Fin N × Fin N)}
    {l : ℕ} (ha : ∀ j : Fin N, j.val < l + w → FromA x j)
    (hb : ∀ j : Fin N, l ≤ j.val → FromB x j)
    (he : ∀ e ∈ E, e.1.val ≤ e.2.val + w ∧ e.2.val ≤ e.1.val + w) :
    Separate x E := by
  intro e hm
  obtain ⟨h₁,h₂⟩ := he e hm
  by_cases h : l ≤ e.1.val ∧ l ≤ e.2.val
  · exact Or.inr ⟨hb _ h.1,hb _ h.2⟩
  · exact Or.inl ⟨ha _ (by omega),ha _ (by omega)⟩

abbrev LocalPair (N : ℕ) (T : Type) := (Fin N × Fin N) → T → T → ℝ

def total (x : Bits k → Bits k → Fin N → T) (E : Finset (Fin N × Fin N))
    (f : LocalPair N T) (a b : Bits k) : ℝ :=
  ∑ e ∈ E, f e (x a b e.1) (x a b e.2)

theorem split {x : Bits k → Bits k → Fin N → T} {E : Finset (Fin N × Fin N)}
    (hx : Separate x E) (f : LocalPair N T) (a b a₀ b₀ : Bits k) :
    total x E f a b = total x E f a b₀ + (total x E f a₀ b - total x E f a₀ b₀) := by
  unfold total
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl ?_
  intro e he
  rcases hx e he with ⟨u,v⟩ | ⟨u,v⟩
  · rw [u a b b₀,v a b b₀,u a₀ b b₀,v a₀ b b₀,sub_self,add_zero]
  · rw [u a a₀ b,v a a₀ b,u a a₀ b₀,v a a₀ b₀,add_sub_cancel]

def read (x : Bits k → Bits k → Fin N → T) (E : Finset (Fin N × Fin N))
    (u d : LocalPair N T) (a b : Bits k) : ℝ :=
  total x E u a b / total x E d a b

theorem comparable {x : Bits k → Bits k → Fin N → T} {E : Finset (Fin N × Fin N)}
    (hx : Separate x E) (u d : LocalPair N T) (hd : ∀ a b, 0 < total x E d a b) :
    RatioProtocol.Comparable (read x E u d) := by
  let z : Bits k := fun _ => false
  have heq (f : LocalPair N T) :
      total x E f = fun a b => total x E f a z + (total x E f z b - total x E f z z) :=
    funext fun a => funext fun b => split hx f a b z z
  unfold read
  conv => arg 1; ext a b; rw [heq u, heq d]
  exact RatioProtocol.ratio (fun a => total x E u a z) (fun a => total x E d a z)
    (fun b => total x E u z b - total x E u z z)
    (fun b => total x E d z b - total x E d z z)
    (fun a b => (split hx d a b z z) ▸ hd a b)

theorem lower (x : Bits k → Bits k → Fin N → T) (E : I → Finset (Fin N × Fin N))
    (u d : I → LocalPair N T) (q : I → ℝ → ℝ) (out : (I → ℝ) → Prop)
    (hx : ∀ i, Separate x (E i)) (hd : ∀ i a b, 0 < total x (E i) (d i) a b)
    (hq : ∀ i, Monotone (q i))
    (hp : ∀ i, RatioProtocol.Fits (read x (E i) (u i) (d i)) (q i) p)
    (hs : ∀ a b, out (fun i => q i (read x (E i) (u i) (d i) a b)) ↔ meets a b) :
    k ≤ 256 * (Fintype.card I * p) :=
  RatioProtocol.lower (fun i => read x (E i) (u i) (d i)) q out
    (fun i => comparable (hx i) (u i) (d i) (hd i)) hq hp hs

#print axioms gap_separates
#print axioms split
#print axioms lower
end Triadic.RealPairs
