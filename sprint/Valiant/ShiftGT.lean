import GT

/-!
Cyclic Boolean correlation. The comparison bound is for exact deterministic
shared comparisons of two private real functions. The output decoder is arbitrary.
-/
namespace Shift
open DisjointCounts QueryTree
variable {n : ℕ} [NeZero n]

def corr (x y : Bits n) (i : Fin n) : Prop :=
  ∃ s : Fin n, x (i+s) = true ∧ y s = true

theorem corr_zero (x y : Bits n) : corr x y 0 ↔ meets x y := by
  simp [corr, meets]

omit [NeZero n] in
theorem one_hot (x : Bits n) (i t : Fin n) :
    corr x (fun s => decide (s = t)) i ↔ x (i+t) = true := by
  simp [corr]

/-- Even an adaptive real decision tree needs this many steps for output zero. -/
theorem adaptive {h : ℕ} (tree : Tree (Bits n) (Bits n) Prop h)
    (hc : ∀ x y, tree.run x y ↔ corr x y 0) : n ≤ 256 * h :=
  GT.lower tree fun x y => (hc x y).trans (corr_zero x y)

/-- Every bit read is an arbitrary comparison or an unprocessed input bit. -/
inductive Read (n : ℕ) where
  | cmp (f g : Bits n → ℝ)
  | left (i : Fin n)
  | right (i : Fin n)

noncomputable def Read.eval (r : Read n) (x y : Bits n) : Bool :=
  match r with
  | .cmp f g => decide (g y ≤ f x)
  | .left i => x i
  | .right i => y i

omit [NeZero n] in
theorem Read.eq_cmp (r : Read n) :
    ∃ (f g : Bits n → ℝ), ∀ x y, r.eval x y = true ↔ g y ≤ f x := by
  cases r with
  | cmp f g => exact ⟨f, g, by simp [eval]⟩
  | left i =>
    refine ⟨fun x => if x i then 1 else 0, fun _ => 1, fun x _ => ?_⟩
    cases hx : x i <;> simp [eval, hx]
  | right i =>
    refine ⟨fun _ => 0, fun y => if y i then 0 else 1, fun _ y => ?_⟩
    cases hy : y i <;> simp [eval, hy]

theorem read_lower {I : Type} [Fintype I] (r : I → Read n) (dec : (I → Bool) → Prop)
    (hc : ∀ x y, dec (fun j => (r j).eval x y) ↔ corr x y 0) :
    n ≤ 256 * Fintype.card I := by
  classical
  let v (j : I) (x y : Bits n) : ℕ := if (r j).eval x y then 1 else 0
  have hval : ∀ j x y, v j x y < 2 ^ 1 := by
    intro j x y
    unfold v
    split <;> decide
  have hcut : ∀ j (t : ℕ), ∃ (f g : Bits n → ℝ), ∀ x y, t ≤ v j x y ↔ g y ≤ f x := by
    intro j t
    by_cases ht : t = 0
    · exact ⟨fun _ => 0, fun _ => 0, by simp [ht]⟩
    by_cases ht' : t = 1
    · obtain ⟨f,g,h⟩ := (r j).eq_cmp
      refine ⟨f,g,fun x y => ?_⟩
      rw [← h x y, ht']
      cases he : (r j).eval x y <;> simp [v, he]
    refine ⟨fun _ => 0, fun _ => 1,fun x y => ?_⟩
    have hn : ¬ t ≤ v j x y := by have := hval j x y; omega
    simp [hn]
  obtain ⟨tree,htree⟩ := QueryTree.simulate v 1 hval hcut
    (fun z => dec fun j => decide (z j = 1))
  have he (x y : Bits n) : (fun j => decide (v j x y = 1)) = (fun j => (r j).eval x y) := by
    funext j
    cases hh : (r j).eval x y <;> simp [v,hh]
  have h := adaptive tree fun x y => by rw [htree, he, hc]
  simpa using h

/-- This is the shared-comparison model. Each fixed local address chooses
one of the two input halves and a coordinate in that half. -/
theorem shared_lower {b d : ℕ} (f g : Fin b → Bits n → ℝ)
    (addr : Fin n → Fin d → Fin n ⊕ Fin n)
    (dec : Fin n → (Fin b → Bool) → (Fin d → Bool) → Prop)
    (hc : ∀ x y : Bits n, ∀ i, dec i (fun j => decide (g j y ≤ f j x))
      (fun k => Sum.elim x y (addr i k)) ↔ corr x y i) :
    n ≤ 256 * (b + d) := by
  let r : Fin b ⊕ Fin d → Read n := Sum.elim
    (fun j => .cmp (f j) (g j)) (fun k => Sum.elim Read.left Read.right (addr 0 k))
  let out := fun a : Fin b ⊕ Fin d → Bool => dec 0 (fun j => a (.inl j)) (fun k => a (.inr k))
  have correct : ∀ x y, out (fun j => (r j).eval x y) ↔ corr x y 0 := by
    intro x y
    have hl : (fun k => (r (.inr k)).eval x y) = (fun k => Sum.elim x y (addr 0 k)) := by
      funext k
      simp only [r, Sum.elim_inr]
      cases addr 0 k <;> rfl
    unfold out
    rw [hl]
    exact hc x y 0
  simpa using read_lower r out correct

end Shift
