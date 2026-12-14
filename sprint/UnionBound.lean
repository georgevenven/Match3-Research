import GridRare

/-!
A sufficient condition for simultaneously distinct states on one input.
The underlying finite sample may be partitioned differently for every
pair of probes, provided all sections admit the indicated comparison test.
-/
noncomputable section
namespace FirstState
open Finset
open scoped Classical

variable {Ω Y : Type} [Fintype Ω] [Nonempty Ω] {n c N : ℕ}

theorem union_bound (hn : 0 < N) (states : Ω → Fin N → Y)
    (small : ∀ i j, i ≠ j →
      N^2 * #(univ.filter fun w => states w i = states w j) < Fintype.card Ω) :
    ∃ w, Function.Injective (states w) := by
  let B := fun z : Fin N × Fin N => univ.filter
    (fun w => z.1 ≠ z.2 ∧ states w z.1 = states w z.2)
  have per (z) : N^2 * #(B z) < Fintype.card Ω := by
    by_cases e : z.1 = z.2
    · simpa [B,e] using Fintype.card_pos (α := Ω)
    · simpa [B,e] using small z.1 z.2 e
  have step : N^2 * #(univ.biUnion B) < N^2 * Fintype.card Ω := calc
    _ ≤ N^2 * ∑ z, #(B z) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ z, N^2 * #(B z) := mul_sum _ _ _
    _ < ∑ _z : Fin N × Fin N, Fintype.card Ω := by
      letI : NeZero N := ⟨hn.ne'⟩
      exact sum_lt_sum_of_nonempty univ_nonempty fun z _ => per z
    _ = _ := by simp [Fintype.card_prod,pow_two]
  have proper : #(univ.biUnion B) < #(univ : Finset Ω) := by
    rw [card_univ]
    exact Nat.lt_of_mul_lt_mul_left step
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card proper
  refine ⟨w, fun i j eq => ?_⟩
  by_contra hij
  exact hw (mem_biUnion.mpr ⟨(i,j), mem_univ _, mem_filter.mpr ⟨mem_univ _,hij,eq⟩⟩)

theorem sections {X : Type} [Fintype X] {r d : ℕ} (B : Finset Ω)
    (section_id : Ω → X) (size : Fintype.card Ω = Fintype.card X * 3^r)
    (test : ∀ x, (#(B.filter fun w => section_id w = x))^9 ≤ 16384^r * (100^9)^d)
    (margin : (N^2)^9 * (16384^r * (100^9)^d) < 19683^r) :
    N^2 * #B < Fintype.card Ω := by
  haveI : Nonempty X := ⟨section_id (Classical.arbitrary Ω)⟩
  have cnt : ∑ x, #(B.filter fun w => section_id w = x) = #B :=
    card_eq_sum_card_fiberwise (f := section_id) (fun _ _ => mem_univ _)
      |>.symm
  rw [← cnt,mul_sum,size]
  calc
    _ < ∑ _x : X, 3^r := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro x _
      apply (Nat.pow_lt_pow_iff_left (n:=9) (by decide)).mp
      rw [mul_pow, ← pow_mul (3 : ℕ) r 9, Nat.mul_comm r 9, pow_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (test x)) margin
    _ = _ := by simp

end FirstState
