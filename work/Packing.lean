import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith

/-!
Packing residues of `ZMod` across `N` token positions.
-/

noncomputable section
open Finset
namespace Packing

/-- Summing over `ZMod M` equals summing over `range M` via `Nat` casts. -/
lemma sum_zmod_eq_sum_range {M : ℕ} [NeZero M] (g : ZMod M → ℂ) :
    ∑ x : ZMod M, g x = ∑ k ∈ range M, g (k : ZMod M) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => g (k : ZMod M))]
  refine Fintype.sum_equiv
    { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      invFun := fun k => (k.val : ZMod M)
      left_inv := fun x => ZMod.natCast_zmod_val x
      right_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt) }
    g (fun k => g (k.val : ZMod M)) (fun x => ?_)
  simp

/-- Summing a function over `ZMod (2 * N)` equals summing pairs `g(p)` and `g(N + p)`
over the `N` positions `p : Fin N`. -/
theorem sum_zmod_two_mul {N : ℕ} [NeZero N] (g : ZMod (2 * N) → ℂ) :
    ∑ x : ZMod (2 * N), g x =
      ∑ p : Fin N, (g ((p : ℕ) : ZMod (2 * N)) + g ((N + p : ℕ) : ZMod (2 * N))) := by
  rw [sum_zmod_eq_sum_range, show range (2 * N) = range (N + N) by rw [two_mul],
    sum_range_add, ← sum_add_distrib, ← Fin.sum_univ_eq_sum_range]

private lemma sum_range_mul_eq (f : ℕ → ℂ) (C N : ℕ) :
    ∑ k ∈ range (C * N), f k =
      ∑ c ∈ range C, ∑ p ∈ range N, f (p + c * N) := by
  induction C with
  | zero => simp
  | succ C ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [Nat.add_comm]

/-- General packing of `ZMod M` into `N` positions with `C` channels (`C * N ≥ M`),
placing `0` when `p + c * N ≥ M`. -/
theorem sum_zmod_packed {M C N : ℕ} [NeZero M] (hM : M ≤ C * N) (g : ZMod M → ℂ) :
    ∑ x : ZMod M, g x =
      ∑ p : Fin N, ∑ c : Fin C,
        if (p : ℕ) + (c : ℕ) * N < M then g (((p : ℕ) + (c : ℕ) * N : ℕ) : ZMod M) else 0 := by
  have h1 :
      ∑ k ∈ range (C * N), (if k < M then g (k : ZMod M) else 0) =
        ∑ k ∈ range M, g (k : ZMod M) := by
    have hsplit : C * N = M + (C * N - M) := (Nat.add_sub_of_le hM).symm
    rw [hsplit, sum_range_add]
    have hfirst :
        ∑ k ∈ range M, (if k < M then g (k : ZMod M) else 0) =
          ∑ k ∈ range M, g (k : ZMod M) :=
      sum_congr rfl fun k hk => if_pos (mem_range.mp hk)
    have hsecond :
        ∑ k ∈ range (C * N - M), (if M + k < M then g ((M + k : ℕ) : ZMod M) else 0) = 0 :=
      sum_eq_zero fun k _ => if_neg (by linarith)
    rw [hfirst, hsecond, add_zero]
  rw [sum_zmod_eq_sum_range, ← h1, sum_range_mul_eq, sum_comm]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun p _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]

end Packing
