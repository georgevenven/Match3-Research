import Mathlib.Analysis.Fourier.ZMod

/-!
The reduction only changes input symbols, never the number or identity of
rows. Its oracle gives exact counts for ordered pairs and a fixed policy
on indices. The two standard policies permit repetition or require three
different indices. No oracle observation of a particular witness is needed.
-/
noncomputable section
namespace CountOracle
open Finset
open scoped Classical
variable {N C : ℕ}

abbrev Rule (N : ℕ) := Fin N → Fin N → Fin N → Prop
abbrev Oracle (N : ℕ) := (Fin N → ℕ) → Fin N → ℕ

def policy (d : Bool) : Rule N := fun i j k => d = true → i ≠ j ∧ i ≠ k ∧ j ≠ k

def qty (r f : Rule N) (i : Fin N) := ∑ j, ∑ k, if r i j k ∧ f i j k then 1 else (0:ℕ)
def add (x : Fin N → ℕ) (i j k : Fin N) := x i + x j + x k

def spec (r : Rule N) (M : ℕ) (x : Fin N → ℕ) :=
  qty r (fun i j k => add x i j k % M = 0)

def implements (r : Rule N) (C : ℕ) (O : Oracle N) :=
  ∀ x : Fin N → ℕ, (∀ i, x i < C) → O x = spec r C x

def exactAt (r : Rule N) (x : Fin N → ℕ) (t : ℕ) :=
  qty r (fun i j k => add x i j k = t)

def hits (r : Rule N) (x : Fin N → ℕ) (t b : ℕ) :=
  qty r (fun i j k => add x i j k % b = t % b)

def both (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ) :=
  qty r (fun i j k => add x i j k % b = t % b ∧ add x i j k % p = t % p)

theorem qty_union {I : Type} (U : Finset I) (r : Rule N) (f : I → Rule N) (g : Rule N)
    (i : Fin N) (he : ∀ j k, g i j k ↔ ∃! a, a ∈ U ∧ f a i j k) 
    (hf : ∀ a ∈ U, ∀ j k, f a i j k → g i j k) :
    ∑ a ∈ U, qty r (f a) i = qty r g i := by
  unfold qty
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k _
  by_cases hr : r i j k
  · by_cases hg : g i j k
    · obtain ⟨a,⟨ha,ha'⟩,hu⟩ := (he j k).mp hg
      rw [sum_eq_single_of_mem a ha]
      · simp [hg,hr,ha']
      intro a' ha' he'
      exact if_neg fun h => he' (hu a' ⟨ha',h.2⟩)
    · rw [if_neg (fun h => hg h.2)]
      exact sum_eq_zero fun a ha => if_neg fun h => hg (hf a ha j k h.2)
  · simp [hr]

theorem mono {r f g : Rule N} (h : ∀ i j k, f i j k → g i j k)
    (i : Fin N) : qty r f i ≤ qty r g i := by
  apply sum_le_sum; intro j _
  apply sum_le_sum; intro k _
  by_cases hf : r i j k ∧ f i j k
  · rw [if_pos hf,if_pos ⟨hf.1,h i j k hf.2⟩]
  · rw [if_neg hf]; exact Nat.zero_le _

theorem exact_le (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ) (i : Fin N) :
    exactAt r x t i ≤ both r x t b p i :=
  mono (fun _ _ _ h => by simp only [h,and_self]) i

theorem wraps {M : ℕ} (r : Rule N) (x : Fin N → ℕ) (hx : ∀ j, x j < M)
    (i : Fin N) : ∑ w : Fin 3, exactAt r x (w.val*M) i = spec r M x i := by
  refine qty_union univ r (fun w : Fin 3 => fun i j k => add x i j k = w.val*M)
    (fun i j k => add x i j k % M = 0) i ?_ ?_
  · intro j k
    have hp : 0 < M := (Nat.zero_le _).trans_lt (hx i)
    have hv : add x i j k < 3*M := by unfold add; have := hx i; have := hx j; have := hx k; omega
    constructor
    · intro h
      have ha := Nat.div_add_mod (add x i j k) M
      rw [h,add_zero,mul_comm] at ha
      refine ⟨⟨add x i j k/M, (Nat.div_lt_iff_lt_mul hp).mpr hv⟩,⟨mem_univ _,ha.symm⟩,?_⟩
      intro b hb
      exact Fin.ext (mul_right_cancel₀ hp.ne' (hb.2.symm.trans ha.symm))
    · rintro ⟨a,⟨_,he⟩,_⟩
      simp [he]
  · intro w _ j k hw; simp [hw]

end CountOracle
