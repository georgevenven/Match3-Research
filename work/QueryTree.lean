import Mathlib.Analysis.Fourier.ZMod

/-!
Deterministic real comparison protocols. Each internal node may use two
arbitrary real-valued functions of the separate private inputs. Both
functions can depend on the entire path from the root.
-/
namespace QueryTree
noncomputable section
open Finset

inductive Tree (X Y Z : Type) : ℕ → Type
  | leaf : Z → Tree X Y Z 0
  | ask {h : ℕ} (f : X → ℝ) (g : Y → ℝ) (yes no : Tree X Y Z h) : Tree X Y Z (h+1)

variable {X Y Z W : Type} {h k : ℕ}

def Tree.run (x : X) (y : Y) : {h : ℕ} → Tree X Y Z h → Z
  | _, .leaf z => z
  | _, .ask f g yes no => if g y ≤ f x then yes.run x y else no.run x y

def Tree.bind (next : Z → Tree X Y W k) :
    {h : ℕ} → Tree X Y Z h → Tree X Y W (k + h)
  | _, .leaf z => next z
  | _, .ask f g yes no => .ask f g (yes.bind next) (no.bind next)

@[simp] theorem Tree.run_bind (t : Tree X Y Z h) (next : Z → Tree X Y W k) (x : X) (y : Y) :
    (t.bind next).run x y = (next (t.run x y)).run x y := by
  induction t with
  | leaf z => rfl
  | ask f g yes no hy hn =>
    simp only [bind, run]
    split <;> assumption

/-- Recover a scalar code by successive comparisons on an interval of length 2^p. -/
theorem search (z : X → Y → ℕ)
    (ht : ∀ t : ℕ, ∃ (f : X → ℝ) (g : Y → ℝ), ∀ x y, t ≤ z x y ↔ g y ≤ f x)
    (p l : ℕ) : ∃ tree : Tree X Y ℕ p, ∀ x y, l ≤ z x y → z x y < l + 2^p →
    tree.run x y = z x y := by
  induction p generalizing l with
  | zero =>
    refine ⟨.leaf l, fun x y hlo hhi => ?_⟩
    simp only [Tree.run, pow_zero] at *
    omega
  | succ p ih =>
    obtain ⟨f, g, hmid⟩ := ht (l + 2^p)
    obtain ⟨hi, hhi⟩ := ih (l + 2^p)
    obtain ⟨lo, hlo⟩ := ih l
    refine ⟨.ask f g hi lo, fun x y ha hb => ?_⟩
    rw [pow_succ] at hb
    simp only [Tree.run, ← hmid]
    split
    · apply hhi <;> omega
    · apply hlo <;> omega

/-- Concatenate a family of scalar protocols. The final answer can be any
function at all of the recovered coordinates. -/
theorem collect {I : Type} [DecidableEq I] (v : I → X → Y → ℕ) (p : ℕ)
    (hv : ∀ i x y, v i x y < 2^p)
    (ht : ∀ i (t : ℕ), ∃ (f : X → ℝ) (g : Y → ℝ), ∀ x y, t ≤ v i x y ↔ g y ≤ f x)
    (s : Finset I) : ∃ tree : Tree X Y (I → ℕ) (#s * p),
      ∀ x y, ∀ i ∈ s, tree.run x y i = v i x y := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [card_empty, Nat.zero_mul]
    exact ⟨.leaf (fun _ : I => 0), by simp⟩
  | @insert i s hi ih =>
    obtain ⟨tail, htail⟩ := ih
    obtain ⟨head, hhead⟩ := search (v i) (ht i) p 0
    rw [card_insert_of_notMem hi, Nat.succ_mul]
    let next (z : ℕ) := tail.bind (fun r => Tree.leaf (Function.update r i z))
    have hz : ∀ z, ∃ u : Tree X Y (I → ℕ) (#s*p),
        ∀ x y, u.run x y = Function.update (tail.run x y) i z := by
      intro z
      have hnext : ∃ u : Tree X Y (I → ℕ) (0+#s*p),
          ∀ x y, u.run x y = Function.update (tail.run x y) i z :=
        ⟨next z, by simp [next, Tree.run]⟩
      rw [Nat.zero_add] at hnext; exact hnext
    choose u hu using hz
    refine ⟨head.bind u, fun x y j hj => ?_⟩
    rw [Tree.run_bind, hu]
    rcases mem_insert.mp hj with rfl | hj
    · rw [Function.update_self]
      exact hhead x y (Nat.zero_le _) (by simpa using hv j x y)
    · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact htail x y j hj

theorem simulate {I : Type} [Fintype I] (v : I → X → Y → ℕ) (p : ℕ)
    (hv : ∀ i x y, v i x y < 2^p)
    (ht : ∀ i (t : ℕ), ∃ (f : X → ℝ) (g : Y → ℝ), ∀ x y, t ≤ v i x y ↔ g y ≤ f x)
    (out : (I → ℕ) → Prop) : ∃ tree : Tree X Y Prop (Fintype.card I * p),
      ∀ x y, tree.run x y ↔ out (fun i => v i x y) := by
  classical
  obtain ⟨t, h⟩ := collect v p hv ht univ
  have ht' : ∃ tree : Tree X Y Prop (0 + #(univ : Finset I) * p),
      ∀ x y, tree.run x y ↔ out (fun i => v i x y) := by
    refine ⟨t.bind (fun a => Tree.leaf (out a)), fun x y => ?_⟩
    rw [Tree.run_bind, Tree.run, show t.run x y = fun i => v i x y from
      funext fun i => h x y i (mem_univ _)]
  rw [Nat.zero_add, card_univ] at ht'; exact ht'

end
end QueryTree
