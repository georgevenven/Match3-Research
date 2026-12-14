import Elementary
import Grid

/-!
The target deletion formula and Newton recursion, derived here by
double counting marked subsets of positions. Polynomial variables belong
to positions. Coincident numerical values do not identify two variables.
-/
noncomputable section
namespace Newton
open Finset Elementary

variable {N : ℕ}

def p (s : Finset (Fin N)) (z : Fin N → ℂ) (t : ℕ) := ∑ i ∈ s, z i ^ (t+1)

/-- Power sum P(t) is indexed from zero, so it is the (t+1)st power sum. -/
def step (P E : ℕ → ℂ) (d : ℕ) : ℂ :=
  (∑ t : Fin (d+1), (-1:ℂ)^t.val * E (d-t.val) * P t.val) / ((d:ℂ)+1)

theorem exclude (s : Finset (Fin N)) (z : Fin N → ℂ) (i : Fin N) (hi : i ∈ s) (d : ℕ) :
    e (s.erase i) z d = ∑ t : Fin (d+1), (-z i)^t.val * e s z (d-t.val) := by
  induction d with
  | zero => simp [zero]
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub, pow_succ' (-z i), mul_assoc, ← mul_sum, ← ih]
    rw [remove s z d i hi]
    ring

theorem weighted_exclude (s : Finset (Fin N)) (z : Fin N → ℂ)
    (i : Fin N) (hi : i ∈ s) (d : ℕ) :
    z i * e (s.erase i) z d =
      ∑ t : Fin (d+1), (-1:ℂ)^t.val * e s z (d-t.val) * z i ^ (t.val+1) := by
  rw [exclude s z i hi d, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [neg_eq_neg_one_mul (z i), mul_pow, pow_succ]
  ring

theorem identity (s : Finset (Fin N)) (z : Fin N → ℂ) (d : ℕ) :
    e s z (d+1) = step (p s z) (e s z) d := by
  have hp : (d:ℂ)+1 ≠ 0 := by
    exact_mod_cast (show d+1 ≠ 0 by omega)
  rw [step, eq_div_iff hp, mul_comm, ← double]
  simp only [p, mul_sum]
  rw [sum_comm (s:=univ) (t:=s)]
  exact sum_congr rfl fun i hi => weighted_exclude s z i hi d

/-- Rounded after each Newton coefficient. Intermediate products are
sums on the double grid and are divided only once at the end of a step. -/
def compute (R : ℝ) (P : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | d+1 => Grid.qc R ((∑ t : Fin (d+1),
      (-1:ℂ)^t.val * compute R P (d-t.val) * P t.val) / ((d:ℂ)+1))
termination_by j => j
decreasing_by omega

theorem succ (R : ℝ) (P : ℕ → ℂ) (d : ℕ) :
    compute R P (d+1) = Grid.qc R (step P (compute R P) d) := by
  rw [compute]
  rfl
end Newton
