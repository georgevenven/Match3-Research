import Windows
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The modular correction can be chosen independently on every input.
The shell counts alone force a polynomial zero test to have large degree.
-/
noncomputable section
namespace Arithmetic.Decoder
open Finset Polynomial

variable {I : Type*} [Fintype I] {n b q t : ℕ}

def shell (s : I → ℕ) (j : ℕ) := univ.filter (fun i => s i = j)

def gap (s : I → ℕ) (b q : ℕ) (U G : I → ℤ) (i : I) : ℤ :=
  (if s i = 0 then (2:ℤ)^b else 0) - U i - 2^(b+q) * G i

theorem unit_le_sq {x : ℤ} (h : x ≠ 0) : 1 ≤ x^2 := by
  rcases lt_or_gt_of_ne h with h'|h'
  · have : x ≤ -1 := by omega
    nlinarith
  · have : 1 ≤ x := by omega
    nlinarith

theorem on_zero {s : I → ℕ} {U G : I → ℤ}
    (hq : 1 ≤ q) {f : ℕ → ℝ}
    (hu : ∀ i, (2:ℝ)^b * f (s i) = U i)
    (he : (∑ i, gap s b q U G i ^ 2) < (4:ℤ)^b * (shell s 0).card) :
    ¬ Multiple q (f 0) := by
  rintro ⟨z,hz⟩
  apply he.not_ge
  calc
    _ = ∑ _i ∈ shell s 0, (4:ℤ)^b := by simp [mul_comm]
    _ ≤ ∑ i ∈ shell s 0, gap s b q U G i ^ 2 := by
      refine sum_le_sum fun i hi => ?_
      have hi' := (mem_filter.mp hi).2
      have heu := hu i
      rw [hi',hz,← mul_assoc,← pow_add] at heu
      have ht : (2:ℤ)^(b+q) * z = U i := by exact_mod_cast heu
      have hn : (1:ℤ) - 2^q * (z + G i) ≠ 0 := by
        obtain ⟨a,ha⟩ : (2:ℤ) ∣ (2:ℤ)^q := dvd_pow_self _ (by omega)
        rw [ha,mul_assoc]
        omega
      have hx : gap s b q U G i = 2^b * (1 - 2^q * (z + G i)) := by
        rw [gap, if_pos hi', ← ht, pow_add]
        ring
      rw [hx,mul_pow,← pow_mul,Nat.mul_comm, pow_mul, show (2:ℤ)^2 = 4 by decide]
      exact le_mul_of_one_le_right (by positivity) (unit_le_sq hn)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem on_heavy {s : I → ℕ} {U G : I → ℤ} {j : ℕ}
    (hj : 0 < j) {f : ℕ → ℝ}
    (hu : ∀ i, (2:ℝ)^b * f (s i) = U i)
    (he : (∑ i, gap s b q U G i ^ 2) < ((shell s j).card : ℤ)) :
    Multiple q (f j) := by
  by_contra h
  apply he.not_ge
  calc
    _ = ∑ _i ∈ shell s j, (1:ℤ) := by simp
    _ ≤ ∑ i ∈ shell s j, gap s b q U G i ^ 2 := by
      refine sum_le_sum fun i hi => unit_le_sq ?_
      intro h0
      have hi' := (mem_filter.mp hi).2
      have hi0 : s i ≠ 0 := by omega
      have ht : U i = (2:ℤ)^(b+q) * (-G i) := by
        rw [gap, if_neg hi0] at h0
        rw [mul_neg]
        omega
      have heu := hu i
      rw [hi',ht] at heu
      push_cast at heu
      rw [pow_add, mul_assoc] at heu
      exact h ⟨-G i,by rw [Int.cast_neg]; exact mul_left_cancel₀ (by positivity) heu⟩
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- An affine change of variable is free. There is no restriction on the
real polynomial coefficients or the size of the integer correction. -/
theorem degree_window (s : I → ℕ) (P : ℝ[X]) (a c : ℝ) (U G : I → ℤ)
    (hq : 1 ≤ q) (ht : 1 ≤ t)
    (hlarge : ∀ j, t ≤ j → j ≤ n → 4^b * (shell s 0).card ≤ (shell s j).card)
    (hu : ∀ i, (2:ℝ)^b * P.eval (a * s i + c) = U i)
    (he : (∑ i, gap s b q U G i ^ 2) < (4:ℤ)^b * (shell s 0).card) :
    n < t + P.natDegree := by
  let f := fun j : ℕ => P.eval (a*j+c)
  by_contra! h
  apply on_zero (f := f) hq hu he
  apply backward (t := t) (low_eval P a c)
  intro j hj h'
  have ht' : (4:ℤ)^b * (shell s 0).card ≤ ((shell s j).card : ℤ) := by
    exact_mod_cast hlarge j hj (by omega)
  exact on_heavy (f := f) (by omega : 0 < j) hu (he.trans_le ht')

#print axioms Arithmetic.Decoder.on_zero
#print axioms Arithmetic.Decoder.on_heavy
#print axioms Arithmetic.Decoder.degree_window
end Arithmetic.Decoder
